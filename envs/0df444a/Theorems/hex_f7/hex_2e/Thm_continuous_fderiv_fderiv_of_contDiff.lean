-- Prove2me | Theorems.hex_f7.hex_2e.Thm_continuous_fderiv_fderiv_of_contDiff
-- name    : continuous_fderiv_fderiv_of_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:02:13.95602+00:00
-- url     : https://prove2.me/theorems/f72e7402-4411-5344-bf58-26b0c7558a43
-- title:
--   continuous fderiv fderiv of cont Diff: continuous fderiv fderiv of cont Diff
-- statement:
--   The continuous fderiv fderiv of cont Diff construction uses the continuous fderiv fderiv of cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3619-L3621
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3619-L3621

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem continuous_fderiv_fderiv_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) := by sorry
