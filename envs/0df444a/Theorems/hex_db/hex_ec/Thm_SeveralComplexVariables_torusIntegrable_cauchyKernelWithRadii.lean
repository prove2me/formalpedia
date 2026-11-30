-- Prove2me | Theorems.hex_db.hex_ec.Thm_SeveralComplexVariables_torusIntegrable_cauchyKernelWithRadii
-- name    : SeveralComplexVariables.torusIntegrable_cauchyKernelWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:07.015756+00:00
-- url     : https://prove2.me/theorems/dbec13aa-f91f-57e0-8565-66309d8d8218
-- title:
--   Several Complex Variables: torus Integrable cauchy Kernel With Radii
-- statement:
--   The vector-valued Cauchy kernel of a continuous function is integrable on a torus whenever
--   the evaluation point lies in the interior polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L31-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L31-L49

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem SeveralComplexVariables.torusIntegrable_cauchyKernelWithRadii {n : ℕ} {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hw : ∀ i, ‖w i - c i‖ < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i)⁻¹) • f z) c R := by sorry
