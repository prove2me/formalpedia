-- Prove2me | Theorems.hex_ff.hex_90.Thm_fderiv_fderiv_planeWave
-- name    : fderiv_fderiv_planeWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:55.697505+00:00
-- url     : https://prove2.me/theorems/ff90917c-0dd3-56fc-920d-e6a62f738aad
-- title:
--   fderiv fderiv plane Wave: fderiv fderiv plane Wave
-- statement:
--   The fderiv fderiv plane Wave construction uses the fderiv fderiv plane Wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4510-L4515
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4510-L4515

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fderiv_fderiv_planeWave (ξ z v w : ℂ) :
    fderiv ℝ (fderiv ℝ (planeWave ξ)) z v w = planeWave ξ z * pwL ξ v * pwL ξ w := by sorry
