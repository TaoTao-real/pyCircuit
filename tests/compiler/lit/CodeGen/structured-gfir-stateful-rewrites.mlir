// Formally verified R4 mask-isolated table rewrite, idempotence, HWIR/Verilog/C++
// lowering, and fail-closed `formal_contract = {rewrite_policy = "forbid"}` gate.
// RUN: %pycircuit_opt %s --gfir-verify -o %t.raw.gfir
// RUN: %pycircuit_opt %t.raw.gfir --gfir-stateful-rewrites --gfir-verify -o %t.rewritten.gfir
// RUN: %pycircuit_opt %t.rewritten.gfir --gfir-stateful-rewrites --gfir-verify -o %t.twice.gfir
// RUN: cmp %t.rewritten.gfir %t.twice.gfir
// RUN: %FileCheck %s --check-prefix=REWRITTEN --input-file=%t.rewritten.gfir
// RUN: %pycircuit_opt %t.rewritten.gfir --gfir-to-hwir --ac-verify-hardware -o %t.rewritten.hwir
// RUN: %pycircuit_emit %t.rewritten.hwir --target verilog --rtl-mode physical > %t.verilog.json
// RUN: %FileCheck %s --check-prefix=VERILOG --input-file=%t.verilog.json
// RUN: %pycircuit_emit %t.rewritten.hwir --target cpp > %t.cpp.json

// A child module carrying `formal_contract = {rewrite_policy = "forbid"}` must
// remain untouched by `--gfir-stateful-rewrites` and drop `formal_contract` cleanly at HWIR.
// REWRITTEN: gfir.module @ForbiddenTable
// REWRITTEN-SAME: formal_contract = {rewrite_policy = "forbid"}
// REWRITTEN: gfir.var @payloads_forbid init
// REWRITTEN-NOT: reset_kind = "none"

// REWRITTEN: gfir.module @MaskedTable
// REWRITTEN: "ac.bits.constant4"() <{pattern = "xxxxxxxxxxxxxxxx"}>
// REWRITTEN: gfir.var @payloads init
// REWRITTEN-SAME: init_kind = "unspecified"
// REWRITTEN-SAME: reset_kind = "none"
// REWRITTEN: gfir.rule @step
// REWRITTEN: gfir.write @seen
// REWRITTEN-NOT: gfir.write @payloads,
// REWRITTEN: gfir.write @payloads[

// VERILOG: .pyc_reset_kind(0)
// VERILOG-SAME: .pyc_has_initial(1'b0)

#loc = {path = "stateful_rewrites.gfir", line = 1 : i64, column = 1 : i64, end_line = 1 : i64, end_column = 2 : i64}
#origin = {site = {definition = @MaskedTable, ast_path = []}, expansion = []}
#origin_f = {site = {definition = @ForbiddenTable, ast_path = []}, expansion = []}
#w1 = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin, value = {kind = "integer", value = #ac.math_int<1>}}>
#w3 = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin, value = {kind = "integer", value = #ac.math_int<3>}}>
#w8 = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin, value = {kind = "integer", value = #ac.math_int<8>}}>
#w16 = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin, value = {kind = "integer", value = #ac.math_int<16>}}>
#w1f = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin_f, value = {kind = "integer", value = #ac.math_int<1>}}>
#w3f = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin_f, value = {kind = "integer", value = #ac.math_int<3>}}>
#w8f = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin_f, value = {kind = "integer", value = #ac.math_int<8>}}>
#w16f = #ac.static_expr<{kind = "literal", location = #loc, origin = #origin_f, value = {kind = "integer", value = #ac.math_int<16>}}>
!b1 = !ac.bits<#w1>
!b3 = !ac.bits<#w3>
!b8 = !ac.bits<#w8>
!b16 = !ac.bits<#w16>
!tbl = !ac.table<[#w8], !b16>
!b1f = !ac.bits<#w1f>
!b3f = !ac.bits<#w3f>
!b8f = !ac.bits<#w8f>
!b16f = !ac.bits<#w16f>
!tblf = !ac.table<[#w8f], !b16f>

module attributes {ac.source_units = [{package = "", path = "stateful_rewrites.py"}], gfir.contract = 1 : i64} {
  gfir.module @ForbiddenTable(%flush: !b1f, %we: !b1f, %idx: !b3f, %din: !b16f) -> (!b16f)
      attributes {domains = ["default"], formal_contract = {rewrite_policy = "forbid"}, input_names = ["flush", "we", "idx", "din"], output_names = ["dout"], source_owner = {package = "", path = "stateful_rewrites.py"}} {
    %z8 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8f
    gfir.var @seen_forbid init %z8 : !b8f
    %z16 = "ac.bits.constant4"() {pattern = "0000000000000000"} : () -> !b16f
    %ztbl = "ac.table.splat"(%z16) {shape = [#w8f]} : (!b16f) -> !tblf
    gfir.var @payloads_forbid init %ztbl : !tblf

    %seen_cur = gfir.read @seen_forbid : !b8f
    %tbl_cur = gfir.read @payloads_forbid : !tblf
    %idx_ext = "ac.bits.resize"(%idx) {mode = "zext"} : (!b3f) -> !b8f
    %sh = "ac.bits.binary"(%seen_cur, %idx_ext) {opcode = "lshr"} : (!b8f, !b8f) -> !b8f
    %one8 = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8f
    %bit = "ac.bits.binary"(%sh, %one8) {opcode = "and"} : (!b8f, !b8f) -> !b8f
    %zero8 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8f
    %unseen = "ac.bits.compare"(%bit, %zero8) {predicate = "eq"} : (!b8f, !b8f) -> !b1f
    %raw, %in_r = "ac.table.get"(%tbl_cur, %idx) : (!tblf, !b3f) -> (!b16f, !b1f)
    %zero16 = "ac.bits.constant4"() {pattern = "0000000000000000"} : () -> !b16f
    %masked = "ac.bits.select"(%unseen, %zero16, %raw) : (!b1f, !b16f, !b16f) -> !b16f

    gfir.rule @step_f(%fl = %flush : !b1f, %w = %we : !b1f, %i = %idx : !b3f, %d = %din : !b16f) -> () {
      gfir.if %fl : !b1f -> () {
        %c0 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8f
        gfir.write @seen_forbid, %c0 : !b8f
        %e0 = "ac.bits.constant4"() {pattern = "0000000000000000"} : () -> !b16f
        %t0 = "ac.table.splat"(%e0) {shape = [#w8f]} : (!b16f) -> !tblf
        gfir.write @payloads_forbid, %t0 : !tblf
        gfir.yield
      } else {
        gfir.if %w : !b1f -> () {
          %s_old = gfir.read @seen_forbid : !b8f
          %o8 = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8f
          %ie = "ac.bits.resize"(%i) {mode = "zext"} : (!b3f) -> !b8f
          %m = "ac.bits.binary"(%o8, %ie) {opcode = "shl"} : (!b8f, !b8f) -> !b8f
          %s_new = "ac.bits.binary"(%s_old, %m) {opcode = "or"} : (!b8f, !b8f) -> !b8f
          gfir.write @seen_forbid, %s_new : !b8f
          gfir.write @payloads_forbid[%i : !b3f], %d : !b16f
          gfir.yield
        } else {
          gfir.yield
        }
        gfir.yield
      }
      gfir.yield
    }
    gfir.yield %masked : !b16f
  }

  gfir.module @MaskedTable(%flush: !b1, %we: !b1, %idx: !b3, %din: !b16) -> (!b16, !b16)
      attributes {domains = ["default"], formal_contract = {rewrite_policy = "lockstep"}, input_names = ["flush", "we", "idx", "din"], output_names = ["dout", "forbid_dout"], source_owner = {package = "", path = "stateful_rewrites.py"}} {
    %z8 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    gfir.var @seen init %z8 : !b8
    %z16 = "ac.bits.constant4"() {pattern = "0000000000000000"} : () -> !b16
    %ztbl = "ac.table.splat"(%z16) {shape = [#w8]} : (!b16) -> !tbl
    gfir.var @payloads init %ztbl : !tbl
    gfir.instance @sub of @ForbiddenTable
    %sub_out = gfir.call @sub(%flush, %we, %idx, %din) : (!b1, !b1, !b3, !b16) -> !b16

    %seen_cur = gfir.read @seen : !b8
    %tbl_cur = gfir.read @payloads : !tbl
    %idx_ext = "ac.bits.resize"(%idx) {mode = "zext"} : (!b3) -> !b8
    %sh = "ac.bits.binary"(%seen_cur, %idx_ext) {opcode = "lshr"} : (!b8, !b8) -> !b8
    %one8 = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
    %bit = "ac.bits.binary"(%sh, %one8) {opcode = "and"} : (!b8, !b8) -> !b8
    %zero8 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    %unseen = "ac.bits.compare"(%bit, %zero8) {predicate = "eq"} : (!b8, !b8) -> !b1
    %raw, %in_r = "ac.table.get"(%tbl_cur, %idx) : (!tbl, !b3) -> (!b16, !b1)
    %zero16 = "ac.bits.constant4"() {pattern = "0000000000000000"} : () -> !b16
    %masked = "ac.bits.select"(%unseen, %zero16, %raw) : (!b1, !b16, !b16) -> !b16

    gfir.rule @step(%fl = %flush : !b1, %w = %we : !b1, %i = %idx : !b3, %d = %din : !b16) -> () {
      gfir.if %fl : !b1 -> () {
        %c0 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
        gfir.write @seen, %c0 : !b8
        %e0 = "ac.bits.constant4"() {pattern = "0000000000000000"} : () -> !b16
        %t0 = "ac.table.splat"(%e0) {shape = [#w8]} : (!b16) -> !tbl
        gfir.write @payloads, %t0 : !tbl
        gfir.yield
      } else {
        gfir.if %w : !b1 -> () {
          %s_old = gfir.read @seen : !b8
          %o8 = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
          %ie = "ac.bits.resize"(%i) {mode = "zext"} : (!b3) -> !b8
          %m = "ac.bits.binary"(%o8, %ie) {opcode = "shl"} : (!b8, !b8) -> !b8
          %s_new = "ac.bits.binary"(%s_old, %m) {opcode = "or"} : (!b8, !b8) -> !b8
          gfir.write @seen, %s_new : !b8
          gfir.write @payloads[%i : !b3], %d : !b16
          gfir.yield
        } else {
          gfir.yield
        }
        gfir.yield
      }
      gfir.yield
    }
    gfir.yield %masked, %sub_out : !b16, !b16
  }
  gfir.root @MaskedTable kind "module" {domains = [{name = "default", edge = "rising", clock = {generated = "pyc_clk"}, reset = {generated = "pyc_rst"}}]}
}
