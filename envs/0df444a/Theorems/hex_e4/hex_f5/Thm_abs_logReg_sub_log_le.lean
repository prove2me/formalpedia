-- Prove2me | Theorems.hex_e4.hex_f5.Thm_abs_logReg_sub_log_le
-- name    : abs_logReg_sub_log_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:20.243498+00:00
-- url     : https://prove2.me/theorems/e4f51058-1116-596b-9923-1132fc88a838
-- title:
--   abs log Reg sub log le: abs log Reg sub log le
-- statement:
--   The abs log Reg sub log le construction uses the abs log Reg sub log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5204-L5228
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5204-L5228

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem abs_logReg_sub_log_le {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : y ≠ 0) :
    |logReg ε y - Real.log ‖y‖| ≤ ε / ‖y‖ := by sorry
