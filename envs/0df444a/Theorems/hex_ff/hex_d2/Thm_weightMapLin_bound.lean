-- Prove2me | Theorems.hex_ff.hex_d2.Thm_weightMapLin_bound
-- name    : weightMapLin_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:27:34.062727+00:00
-- url     : https://prove2.me/theorems/ffd2ecad-d5f0-58b5-8a62-607c280a28a9
-- title:
--   weight Map Lin bound: weight Map Lin bound
-- statement:
--   The weight Map Lin bound construction uses the weight Map Lin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1114-L1125
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1114-L1125

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem weightMapLin_bound (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (φ : BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ) :
    ‖weightMapLin ha hA φ‖ ≤ ((measureUnivNNReal (volume.restrict (ball (0 : ℂ) 1)) : ℝ) ^ (2 : ENNReal).toReal⁻¹ * A) * ‖φ‖ := by sorry
