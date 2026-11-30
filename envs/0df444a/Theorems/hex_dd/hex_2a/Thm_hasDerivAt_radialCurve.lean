-- Prove2me | Theorems.hex_dd.hex_2a.Thm_hasDerivAt_radialCurve
-- name    : hasDerivAt_radialCurve
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:59.616134+00:00
-- url     : https://prove2.me/theorems/dd2a59fe-2fcd-495b-a978-2852024273ac
-- title:
--   has Deriv At radial Curve: has Deriv At radial Curve
-- statement:
--   Radial derivative of `s ↦ F(s e^{iθ})`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2218-L2227
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2218-L2227

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem hasDerivAt_radialCurve (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {s θ : ℝ} (hs : (s : ℂ) * exp (θ * I) ∈ U) :
    HasDerivAt (fun t : ℝ => F (t * exp (θ * I))) (exp (θ * I) * deriv F (s * exp (θ * I))) s := by sorry
