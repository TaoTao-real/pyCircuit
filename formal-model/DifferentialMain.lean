/-
  SPDX-License-Identifier: BSD-3-Clause
  DifferentialMain: Executable Lean 4 differential oracle for `PycHwModel.FourState`
  against C++20 `include/gfsim/four_state.h` and Z3 `FourStateVec`.

  Input line format (whitespace-separated decimal Nats):
    not       W V K Z
    zext      W V K Z OUT_W
    sext      W V K Z OUT_W
    trunc     W V K Z OUT_W
    extract   W V K Z OUT_W LOW
    <binop>   W V1 K1 Z1 V2 K2 Z2      (and/or/xor/add/sub/mul/udiv/urem/case_eq/eq/ne/ult/ule/ugt/uge/slt/sle/sgt/sge)
    concat    W1 V1 K1 Z1 W2 V2 K2 Z2
    <shift>   W1 V1 K1 Z1 W2 V2 K2 Z2  (shl/lshr/ashr)
    select    W CV CK CZ TV TK TZ FV FK FZ
  Output line format:
    OUT_W OUT_V OUT_K OUT_Z
-/
import PycHwModel.FourState

open PycHwModel

def mkFS (w v k z : Nat) : FourState w :=
  FourState.fromDisjointMasks (BitVec.ofNat w v) (BitVec.ofNat w k) (BitVec.ofNat w z)

def fmtFS {w : Nat} (x : FourState w) : String :=
  s!"{w} {x.val.toNat} {x.known.toNat} {x.z.toNat}"

def evalLine (line : String) : Option String := do
  let toks := line.trim.splitOn " " |>.filter (fun s => !s.isEmpty)
  match toks with
  | [] => none
  | ["not", w, v, k, z] =>
    let wn := w.toNat!
    some (fmtFS (FourState.bitNot (mkFS wn v.toNat! k.toNat! z.toNat!)))
  | ["zext", w, v, k, z, outW] =>
    some (fmtFS (FourState.zeroExtend outW.toNat! (mkFS w.toNat! v.toNat! k.toNat! z.toNat!)))
  | ["sext", w, v, k, z, outW] =>
    some (fmtFS (FourState.signExtend outW.toNat! (mkFS w.toNat! v.toNat! k.toNat! z.toNat!)))
  | ["trunc", w, v, k, z, outW] =>
    some (fmtFS (FourState.truncate outW.toNat! (mkFS w.toNat! v.toNat! k.toNat! z.toNat!)))
  | ["extract", w, v, k, z, outW, low] =>
    some (fmtFS (FourState.extract outW.toNat! (mkFS w.toNat! v.toNat! k.toNat! z.toNat!) low.toNat!))
  | ["concat", w1, v1, k1, z1, w2, v2, k2, z2] =>
    let a := mkFS w1.toNat! v1.toNat! k1.toNat! z1.toNat!
    let b := mkFS w2.toNat! v2.toNat! k2.toNat! z2.toNat!
    some (fmtFS (FourState.concat a b))
  | ["shl", w1, v1, k1, z1, w2, v2, k2, z2] =>
    let a := mkFS w1.toNat! v1.toNat! k1.toNat! z1.toNat!
    let b := mkFS w2.toNat! v2.toNat! k2.toNat! z2.toNat!
    some (fmtFS (FourState.shl a b))
  | ["lshr", w1, v1, k1, z1, w2, v2, k2, z2] =>
    let a := mkFS w1.toNat! v1.toNat! k1.toNat! z1.toNat!
    let b := mkFS w2.toNat! v2.toNat! k2.toNat! z2.toNat!
    some (fmtFS (FourState.lshr a b))
  | ["ashr", w1, v1, k1, z1, w2, v2, k2, z2] =>
    let a := mkFS w1.toNat! v1.toNat! k1.toNat! z1.toNat!
    let b := mkFS w2.toNat! v2.toNat! k2.toNat! z2.toNat!
    some (fmtFS (FourState.ashr a b))
  | ["select", w, cv, ck, cz, tv, tk, tz, fv, fk, fz] =>
    let wn := w.toNat!
    let c := mkFS 1 cv.toNat! ck.toNat! cz.toNat!
    let t := mkFS wn tv.toNat! tk.toNat! tz.toNat!
    let f := mkFS wn fv.toNat! fk.toNat! fz.toNat!
    some (fmtFS (FourState.select c t f))
  | [op, w, v1, k1, z1, v2, k2, z2] =>
    let wn := w.toNat!
    let a := mkFS wn v1.toNat! k1.toNat! z1.toNat!
    let b := mkFS wn v2.toNat! k2.toNat! z2.toNat!
    match op with
    | "and"     => some (fmtFS (FourState.bitAnd a b))
    | "or"      => some (fmtFS (FourState.bitOr a b))
    | "xor"     => some (fmtFS (FourState.bitXor a b))
    | "add"     => some (fmtFS (FourState.add a b))
    | "sub"     => some (fmtFS (FourState.sub a b))
    | "mul"     => some (fmtFS (FourState.mul a b))
    | "udiv"    => some (fmtFS (FourState.udiv a b))
    | "urem"    => some (fmtFS (FourState.urem a b))
    | "case_eq" => some (fmtFS (FourState.compare .caseEq a b))
    | "eq"      => some (fmtFS (FourState.compare .eq a b))
    | "ne"      => some (fmtFS (FourState.compare .ne a b))
    | "ult"     => some (fmtFS (FourState.compare .ult a b))
    | "ule"     => some (fmtFS (FourState.compare .ule a b))
    | "ugt"     => some (fmtFS (FourState.compare .ugt a b))
    | "uge"     => some (fmtFS (FourState.compare .uge a b))
    | "slt"     => some (fmtFS (FourState.compare .slt a b))
    | "sle"     => some (fmtFS (FourState.compare .sle a b))
    | "sgt"     => some (fmtFS (FourState.compare .sgt a b))
    | "sge"     => some (fmtFS (FourState.compare .sge a b))
    | _         => none
  | _ => none

partial def processStdin (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  match evalLine line with
  | some res =>
    stdout.putStrLn res
  | none =>
    if !line.trim.isEmpty then
      throw (IO.userError s!"unrecognized oracle vector: {line.trim}")
  processStdin stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  processStdin stdin stdout
  stdout.flush
