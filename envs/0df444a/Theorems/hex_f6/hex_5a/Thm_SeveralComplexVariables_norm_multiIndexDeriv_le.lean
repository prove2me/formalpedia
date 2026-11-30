-- Prove2me | Theorems.hex_f6.hex_5a.Thm_SeveralComplexVariables_norm_multiIndexDeriv_le
-- name    : SeveralComplexVariables.norm_multiIndexDeriv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:57.321766+00:00
-- url     : https://prove2.me/theorems/f65a1972-4103-5e9d-a35b-b1136427d9c8
-- title:
--   Several Complex Variables: norm multi Index Deriv le
-- statement:
--   Cauchy's estimate for every mixed derivative, with the usual multi-index factorial
--   and a separate radius in each coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L316-L326
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L316-L326

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]

theorem SeveralComplexVariables.norm_multiIndexDeriv_le {f : (Fin d → ℂ) → E} {c : Fin d → ℂ}
    {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) (m : Fin d → ℕ) :
    ‖multiIndexDeriv m f c‖ ≤ (∏ i, ((m i).factorial : ℝ)) * (M * ∏ i, (R i)⁻¹ ^ m i) := by sorry
