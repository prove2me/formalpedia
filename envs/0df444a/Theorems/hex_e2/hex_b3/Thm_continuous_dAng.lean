-- Prove2me | Theorems.hex_e2.hex_b3.Thm_continuous_dAng
-- name    : continuous_dAng
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:22.248145+00:00
-- url     : https://prove2.me/theorems/e2b3eaef-fc82-5195-b167-45e4ab57a01c
-- title:
--   continuous d Ang: continuous d Ang
-- statement:
--   The continuous d Ang construction uses the continuous d Ang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2189-L2195
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2189-L2195

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem continuous_dAng (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) (hDU : closedBall (0 : ℂ) 1 ⊆ U)
    (hF : DifferentiableOn ℂ F U) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Continuous (dAng F r) := by sorry
