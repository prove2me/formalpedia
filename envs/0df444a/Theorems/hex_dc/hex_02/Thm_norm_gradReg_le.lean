-- Prove2me | Theorems.hex_dc.hex_02.Thm_norm_gradReg_le
-- name    : norm_gradReg_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:12:52.659813+00:00
-- url     : https://prove2.me/theorems/dc02ad65-3956-5879-83c7-1ca1b88fe591
-- title:
--   norm grad Reg le: norm grad Reg le
-- statement:
--   The norm grad Reg le construction uses the norm grad Reg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5159-L5164
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5159-L5164

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem norm_gradReg_le {ε : ℝ} (hε : 0 < ε) (y : ℂ) : ‖gradReg ε y‖ ≤ 1 / ε := by sorry
