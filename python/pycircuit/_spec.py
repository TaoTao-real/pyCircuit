"""Bind Python definitions to an externally checked NDF 0.2 specification.

NDF owns document parsing, identities and graph validation. This adapter only
locates standard source comments and projects their bindings into NDF Markdown;
it does not infer that an implementation satisfies a requirement.
"""

from __future__ import annotations

import ast
import hashlib
import io
import json
import os
import shutil
import subprocess
import tokenize
from pathlib import Path

_ALLOWED_SPEC_CONTRACT_KEYS = frozenset(
    {
        "ndf_implements",
        "ndf_verifies",
        "ndf_options",
        "rewrite_policy",
        "assumes",
        "ensures",
        "invariants",
        "notes",
    }
)
_ALLOWED_SPEC_REWRITE_POLICIES = frozenset({"forbid", "lockstep", "elastic"})


def _normalize_clause_list(raw: object, *, loc: str, key: str) -> list[str]:
    if isinstance(raw, str) and raw:
        return [raw]
    if (
        isinstance(raw, list | tuple)
        and raw
        and all(isinstance(x, str) and x for x in raw)
    ):
        return list(raw)
    raise ValueError(f"{loc}: contract {key} requires a non-empty clause ID or list")


def _bindings_and_contracts(path: Path, root: Path) -> tuple[list[dict], list[dict]]:
    text = path.read_text()
    lines = text.splitlines()
    rel_path = path.relative_to(root).as_posix()
    file_sha = hashlib.sha256(text.encode()).hexdigest()
    definitions: dict[int, str] = {}
    contracts: list[dict] = []
    raw_bindings: list[dict] = []

    def visit(node, parents=()):
        for child in ast.iter_child_nodes(node):
            names = parents
            if isinstance(child, ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef):
                names += (child.name,)
                full_sym = ".".join(names)
                start = min([child.lineno] + [d.lineno for d in child.decorator_list])
                definitions[start] = full_sym
                for dec in child.decorator_list:
                    if not isinstance(dec, ast.Call):
                        continue
                    target = dec.func
                    dname = (
                        target.attr
                        if isinstance(target, ast.Attribute)
                        else (target.id if isinstance(target, ast.Name) else "")
                    )
                    if dname not in ("module", "rule", "method"):
                        continue
                    for kw in dec.keywords:
                        if kw.arg != "contract":
                            continue
                        if (
                            isinstance(kw.value, ast.Constant)
                            and kw.value.value is None
                        ):
                            continue
                        loc = f"{path}:{kw.value.lineno}"
                        try:
                            parsed = ast.literal_eval(kw.value)
                        except (ValueError, SyntaxError) as exc:
                            raise ValueError(
                                f"{loc}: contract must be a pure literal dict"
                            ) from exc
                        if not isinstance(parsed, dict):
                            raise ValueError(f"{loc}: contract must be a dict")
                        unknown = set(parsed) - _ALLOWED_SPEC_CONTRACT_KEYS
                        if unknown:
                            raise ValueError(
                                f"{loc}: unsupported contract keys {sorted(unknown)}"
                            )
                        rp = parsed.get("rewrite_policy", "lockstep")
                        if rp not in _ALLOWED_SPEC_REWRITE_POLICIES:
                            raise ValueError(f"{loc}: invalid rewrite_policy {rp!r}")
                        if "ndf_implements" in parsed:
                            raw_bindings.append(
                                {
                                    "path": rel_path,
                                    "symbol": full_sym,
                                    "line": kw.value.lineno,
                                    "role": "implements",
                                    "targets": _normalize_clause_list(
                                        parsed["ndf_implements"],
                                        loc=loc,
                                        key="ndf_implements",
                                    ),
                                    "sha256": file_sha,
                                    "origin": "contract",
                                }
                            )
                        if "ndf_verifies" in parsed:
                            raw_bindings.append(
                                {
                                    "path": rel_path,
                                    "symbol": full_sym,
                                    "line": kw.value.lineno,
                                    "role": "verifies",
                                    "targets": _normalize_clause_list(
                                        parsed["ndf_verifies"],
                                        loc=loc,
                                        key="ndf_verifies",
                                    ),
                                    "sha256": file_sha,
                                    "origin": "contract",
                                }
                            )
                        opt_targets = (
                            _normalize_clause_list(
                                parsed["ndf_options"], loc=loc, key="ndf_options"
                            )
                            if "ndf_options" in parsed
                            else []
                        )
                        assumes = parsed.get("assumes", [])
                        if isinstance(assumes, str):
                            assumes = [assumes]
                        contracts.append(
                            {
                                "path": rel_path,
                                "symbol": full_sym,
                                "line": kw.value.lineno,
                                "decorator": dname,
                                "rewrite_policy": rp,
                                "ndf_options": opt_targets,
                                "assumes": (
                                    list(assumes)
                                    if isinstance(assumes, list | tuple)
                                    else []
                                ),
                            }
                        )
            visit(child, names)

    visit(ast.parse(text, filename=str(path)))
    for token in tokenize.generate_tokens(io.StringIO(text).readline):
        if token.type != tokenize.COMMENT:
            continue
        comment = token.string[1:].lstrip()
        if not comment.startswith("ndf:"):
            continue
        cursor = token.start[0]
        while cursor < len(lines) and (
            not lines[cursor].strip() or lines[cursor].lstrip().startswith("#")
        ):
            cursor += 1
        symbol = definitions.get(cursor + 1)
        if symbol is None:
            raise ValueError(f"{path}:{token.start[0]}: NDF binding needs a definition")
        for item in comment[4:].split():
            role, separator, targets = item.partition("=")
            if role not in ("implements", "verifies") or not separator or not targets:
                raise ValueError(f"{path}:{token.start[0]}: invalid source NDF binding")
            raw_bindings.append(
                {
                    "path": rel_path,
                    "symbol": symbol,
                    "line": token.start[0],
                    "role": role,
                    "targets": targets.split(","),
                    "sha256": file_sha,
                }
            )

    # Coalesce bindings sharing (path, symbol, role) so generated NDF anchor IDs stay unique.
    merged: dict[tuple[str, str, str], dict] = {}
    for b in raw_bindings:
        k = (b["path"], b["symbol"], b["role"])
        if k not in merged:
            merged[k] = dict(b, targets=list(b["targets"]))
        else:
            existing = merged[k]["targets"]
            for t in b["targets"]:
                if t not in existing:
                    existing.append(t)
    return list(merged.values()), contracts


def _bindings(path: Path, root: Path) -> list[dict]:
    bindings, _ = _bindings_and_contracts(path, root)
    return bindings


def _ndf(
    executable: str,
    arguments: list[str],
    output: Path,
    git_ceiling: Path | None = None,
) -> dict:
    output.with_suffix(".command.json").write_text(
        json.dumps([executable, *arguments], indent=2) + "\n"
    )
    environment = None
    if git_ceiling is not None:
        # A generated graph is not a Git checkout. Avoid attributing it to an
        # unrelated output-container repository. NDF records its unknown revision;
        # the separately built input indexes retain actual source revisions.
        environment = dict(os.environ, GIT_CEILING_DIRECTORIES=str(git_ceiling))
        for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR"):
            environment.pop(name, None)
        output.with_suffix(".environment.json").write_text(
            json.dumps({"GIT_CEILING_DIRECTORIES": str(git_ceiling)}, indent=2) + "\n"
        )
    run = subprocess.run(
        [executable, *arguments],
        capture_output=True,
        text=True,
        timeout=180,
        env=environment,
    )
    output.write_text(run.stdout)
    output.with_suffix(".stderr").write_text(run.stderr)
    output.with_suffix(".rc").write_text(str(run.returncode) + "\n")
    data = json.loads(run.stdout)
    if run.returncode or data.get("schema_version") != "0.1" or not data.get("ok"):
        raise ValueError(f"NDF {arguments[0]} failed; see {output}")
    return data


def _coverage(executable: str, index: Path, prefix: Path) -> dict:
    native = _ndf(
        executable,
        ["report", "coverage", "--index", str(index)],
        prefix.with_suffix(".json"),
    )["data"]
    inventory = _ndf(
        executable,
        [
            "query",
            "--index",
            str(index),
            "--expression",
            "kind=requirement and modality=must and refinement=L1",
        ],
        prefix.with_name(prefix.name + "-inventory.json"),
    )["data"]
    eligible = [node["id"] for node in inventory if node["status"] == "active"]
    drafts = [node["id"] for node in inventory if node["status"] == "draft"]
    return {
        "native_report": native,
        "eligible_active_l1_must": eligible,
        "draft_l1_must": drafts,
        "interpretation": (
            "NOT_APPLICABLE_NO_ACTIVE_L1_MUST"
            if not eligible
            else "GAPS" if native["unverified"] else "NO_GAPS_IN_ACTIVE_L1_SCOPE"
        ),
        "scope": "Pinned native coverage checks active must L1 requirements and incoming verifies edges only",
    }


def check_spec(
    source: str,
    executable: str,
    output: str,
    before: str | None = None,
    formal_evidence: str | None = None,
) -> dict:
    root = Path(source).resolve(strict=True)
    if before is not None and Path(before).resolve(strict=True) == root:
        raise ValueError("--before must name a distinct source snapshot")
    evidence_path = (
        Path(formal_evidence).resolve(strict=True)
        if formal_evidence is not None
        else None
    )
    destination = Path(output).resolve()
    # Never replace a prior receipt, source directory, or generated index.
    destination.mkdir(parents=True, exist_ok=False)
    receipt = destination / "spec-check.json"
    report = {
        "schema": "pycircuit-spec-check-v1",
        "status": "INCOMPLETE",
        "approval": "NOT_RECORDED",
        "semantic_validation": "NOT_RUN",
    }
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    version = subprocess.run(
        [executable, "--machine-version"], capture_output=True, text=True, timeout=180
    )
    (destination / "ndf-version.json").write_text(version.stdout)
    (destination / "ndf-version.rc").write_text(str(version.returncode) + "\n")
    identity = json.loads(version.stdout)
    if version.returncode or identity.get("format_version") != "0.2":
        raise ValueError("spec-check requires the pinned NDF 0.2 CLI")
    report["ndf_version"] = identity
    index = destination / "spec.sqlite"
    _ndf(
        executable,
        ["build", "--root", str(root), "--output", str(index)],
        destination / "build.json",
    )
    _ndf(executable, ["check", "--root", str(root)], destination / "check.json")
    exported = destination / "spec.ndf.json"
    _ndf(
        executable,
        [
            "export",
            "--index",
            str(index),
            "--output",
            str(exported),
            "--format",
            "ndf-json",
        ],
        destination / "export.json",
    )
    graph = json.loads(exported.read_text())
    nodes = {node["id"]: node for node in graph["nodes"]}
    requirements = [n for n in nodes.values() if n["kind"] == "requirement"]
    if not requirements or not any(n["refinement"] == "L1" for n in requirements):
        raise ValueError(
            "NDF graph has no L1 requirements; check heading/metadata adjacency"
        )
    projects = {identity.removeprefix("ndf://").split("/")[0] for identity in nodes}
    if len(projects) != 1:
        raise ValueError("source binding requires one owning NDF project")
    project = projects.pop()
    bindings = []
    source_contracts = []
    for path in sorted(root.rglob("*.py")):
        if any(
            p.startswith(".") or p == "__pycache__"
            for p in path.relative_to(root).parts
        ):
            continue
        file_bindings, file_contracts = _bindings_and_contracts(path, root)
        bindings.extend(file_bindings)
        source_contracts.extend(file_contracts)
    if not bindings:
        raise ValueError("no implements/verifies source bindings")
    contract_policies: dict[str, str] = {}
    for c_entry in source_contracts:
        c_entry["ndf_options"] = [
            opt if opt.startswith("ndf://") else f"ndf://{project}/{opt}"
            for opt in c_entry["ndf_options"]
        ]
        for opt_target in c_entry["ndf_options"]:
            if opt_target not in nodes:
                raise ValueError(
                    f"{c_entry['path']}:{c_entry['line']}: unknown option clause {opt_target}"
                )
            if nodes[opt_target]["kind"] not in ("option", "decision"):
                raise ValueError(
                    f"{opt_target}: ndf_options requires an option or decision clause"
                )
        if c_entry["assumes"] and evidence_path is None:
            raise ValueError(
                f"{c_entry['path']}:{c_entry['line']}: contract assumes requires --formal-evidence"
            )
        base_sym = str(c_entry["symbol"]).split(".")[0]
        if c_entry["rewrite_policy"] == "forbid":
            contract_policies[str(c_entry["symbol"])] = "forbid"
            contract_policies[base_sym] = "forbid"
            contract_policies[str(c_entry["path"])] = "forbid"
        else:
            contract_policies.setdefault(
                str(c_entry["symbol"]), str(c_entry["rewrite_policy"])
            )
            contract_policies.setdefault(base_sym, str(c_entry["rewrite_policy"]))
    for binding in bindings:
        binding["targets"] = [
            target if target.startswith("ndf://") else f"ndf://{project}/{target}"
            for target in binding["targets"]
        ]
        for target in binding["targets"]:
            if target not in nodes:
                raise ValueError(
                    f"{binding['path']}:{binding['line']}: unknown clause {target}"
                )
            expected = (
                "requirement" if binding["role"] == "implements" else "verification"
            )
            if nodes[target]["kind"] != expected:
                raise ValueError(
                    f"{target}: {binding['role']} requires a {expected} clause"
                )
    l2 = {n["id"] for n in requirements if n["refinement"] == "L2"}
    implemented = {
        t for b in bindings if b["role"] == "implements" for t in b["targets"]
    }
    verified = {t for b in bindings if b["role"] == "verifies" for t in b["targets"]}
    verification = {n["id"] for n in nodes.values() if n["kind"] == "verification"}
    if not l2 or l2 - implemented or not verification or verification - verified:
        raise ValueError(
            f"unbound Spec/verification clauses: {sorted((l2 - implemented) | (verification - verified))}"
        )
    covered = {
        edge["target"]
        for edge in graph["edges"]
        if edge["type"] == "verifies" and edge["source"] in verified
    }
    while True:
        parents = {
            edge["target"]
            for edge in graph["edges"]
            if edge["type"] == "refines" and edge["source"] in covered
        }
        if parents <= covered:
            break
        covered.update(parents)
    required = {n["id"] for n in requirements if n["refinement"] in ("L1", "L2")}
    if required - covered:
        raise ValueError(
            f"requirements without bound verification: {sorted(required - covered)}"
        )

    # The pinned NDF CLI has no Python adapter. Feed it standard Markdown source
    # and test nodes rather than forking its parser or creating another Spec.
    stage = destination / "bound-project"
    stage.mkdir()
    paths = sorted({n["source"]["path"] for n in nodes.values()})
    for path in paths:
        if Path(path).is_absolute() or ".." in Path(path).parts:
            raise ValueError("Spec sources must retain confined relative paths")
        original = (root / path).resolve(strict=True)
        if not original.is_relative_to(root) or original.suffix not in (".md", ".json"):
            raise ValueError(
                "binding projection requires local Markdown Spec or NDF JSON evidence"
            )
        target = stage / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
    bindings_path = "__pycircuit__/bindings.md"
    if bindings_path in paths:
        raise ValueError("Spec occupies the generated binding path")
    (stage / "ndf.yaml").write_text(
        f'format_version: "0.2"\nproject: {project}\nroots: '
        + json.dumps(paths + [bindings_path])
        + "\nid_prefixes: [SRC, TEST]\ndomains: []\npolicies: {}\n"
    )
    (stage / "ndf.lock").write_text('format_version: "0.1"\ndependencies: {}\n')
    text = (
        "---\ndoc_id: SRC-DOC-BINDINGS\nstatus: draft\nauthority: generated\n"
        f"owner: {project}\n---\n\n# Source and verification bindings\n\n"
    )
    references = {n["id"] for n in requirements if n["refinement"] == "L0"}
    if not references:
        references = {n["id"] for n in requirements if n["refinement"] == "L1"}
    for binding in bindings:
        kind = "source" if binding["role"] == "implements" else "test"
        key = f"{binding['path']}\0{binding['symbol']}\0{binding['role']}"
        identity = (
            ("SRC" if kind == "source" else "TEST")
            + "-"
            + hashlib.sha256(key.encode()).hexdigest()[:16].upper()
        )
        targets = ",".join(binding["targets"])
        binding["node"] = f"ndf://{project}/{identity}"
        references.add(f"ndf://{project}/{identity}")
        text += (
            f"## {binding['path']}:{binding['symbol']} {{#{identity}}}\n"
            f"<!-- ndf: kind={kind} status=draft {binding['role']}={targets} -->\n\n"
            f"Source: `{binding['path']}:{binding['line']}`, symbol `{binding['symbol']}`.\n"
            f"Content SHA256: `{binding['sha256']}`. This records a binding, not a proof.\n\n"
        )
    text += (
        "## Design trace entry {#SRC-TRACE-ENTRY}\n"
        "<!-- ndf: kind=information status=draft references="
        + ",".join(sorted(references))
        + " -->\n\nNavigation over the actual intent and bound definitions; not a conformance claim.\n"
    )
    generated = stage / bindings_path
    generated.parent.mkdir(parents=True)
    generated.write_text(text)
    bound_index = destination / "bound.sqlite"
    _ndf(
        executable,
        ["build", "--root", str(stage), "--output", str(bound_index)],
        destination / "bound-build.json",
        git_ceiling=destination,
    )
    _ndf(executable, ["check", "--root", str(stage)], destination / "bound-check.json")
    gate = {
        "binding_diff_origin": "Authored Spec/evidence versus the same inputs plus Python bindings/navigation; not a version or approved-baseline comparison",
        "binding_diff": _ndf(
            executable,
            ["diff", str(index), str(bound_index)],
            destination / "binding-diff.json",
        )["data"],
        "coverage_input": _coverage(executable, index, destination / "coverage-input"),
        "coverage_bound": _coverage(
            executable, bound_index, destination / "coverage-bound"
        ),
        "trace": _ndf(
            executable,
            [
                "trace",
                f"ndf://{project}/SRC-TRACE-ENTRY",
                "--index",
                str(bound_index),
                "--edge",
                "references",
                "--edge",
                "implements",
                "--edge",
                "verifies",
                "--edge",
                "refines",
                "--edge",
                "evidenced-by",
            ],
            destination / "trace.json",
        )["data"],
    }
    if before is not None:
        previous = check_spec(before, executable, str(destination / "before"))
        if previous["project"] != project:
            raise ValueError("--before must belong to the same NDF project")
        gate["version_comparison"] = {
            "before_source": str(Path(before).resolve()),
            "after_source": str(root),
            "authority": "Caller-selected source snapshots; no approved baseline is inferred",
            "spec_diff": _ndf(
                executable,
                ["diff", str(destination / "before/spec.sqlite"), str(index)],
                destination / "version-diff.json",
            )["data"],
            "bound_diff": _ndf(
                executable,
                ["diff", str(destination / "before/bound.sqlite"), str(bound_index)],
                destination / "bound-version-diff.json",
            )["data"],
            "coverage_before": previous["agent_gate"]["coverage_bound"],
            "coverage_after": gate["coverage_bound"],
        }
    if evidence_path is not None:
        from .formal.ndf_evidence import validate_ndf_formal_evidence

        evidence_payload = json.loads(evidence_path.read_text(encoding="utf-8"))
        if not isinstance(evidence_payload, dict):
            raise ValueError("formal evidence file must contain a JSON object")
        formal_summary = validate_ndf_formal_evidence(
            evidence_payload,
            project=project,
            known_verification_clauses=verification,
            contract_policies=contract_policies,
        )
        shutil.copyfile(evidence_path, destination / "formal-evidence.json")
        report["semantic_validation"] = formal_summary["semantic_status"]
        report["formal_evidence"] = formal_summary
    if source_contracts:
        report["contracts"] = source_contracts
    report.update(
        status="PASS",
        scope="NDF syntax, clause identity and Python definition binding; not behavioral conformance",
        spec_statuses=sorted({n["status"] for n in nodes.values()}),
        clauses=len(nodes),
        project=project,
        bindings=bindings,
        agent_gate=gate,
    )
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    return report
