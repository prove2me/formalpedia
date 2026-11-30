-- Prove2me | Theorems.hex_ef.hex_5d.Thm_convolution_rungeBump_eq_zero
-- name    : convolution_rungeBump_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:04:45.888452+00:00
-- url     : https://prove2.me/theorems/ef5d7303-1d45-5a9a-b768-a68cbe791648
-- title:
--   convolution runge Bump eq zero: convolution runge Bump eq zero
-- statement:
--   The smoothed density vanishes outside `cthickening δ B`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4543-L4555
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4543-L4555

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem convolution_rungeBump_eq_zero {B : Set ℂ} {δ ρ1 : ℝ} (hρ1 : 0 < ρ1) (hρδ : ρ1 ≤ δ)
    {F : ℂ → ℂ} (hFB : ∀ t ∉ B, F t = 0) {z : ℂ} (hz : z ∉ cthickening δ B) :
    (F ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ)) z = 0 := by sorry
