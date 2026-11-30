-- Prove2me | Theorems.hex_ff.hex_b7.Thm_fderiv_cutB_eq_zero
-- name    : fderiv_cutB_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:06.968926+00:00
-- url     : https://prove2.me/theorems/ffb75fcd-9ba8-516a-9648-dee70fc73e7c
-- title:
--   fderiv cut B eq zero: fderiv cut B eq zero
-- statement:
--   The fderiv cut B eq zero construction uses the fderiv cut B eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7502-L7516
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7502-L7516

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem fderiv_cutB_eq_zero {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∉ annLayer t) :
    fderiv ℝ (cutB t) z = 0 := by sorry
