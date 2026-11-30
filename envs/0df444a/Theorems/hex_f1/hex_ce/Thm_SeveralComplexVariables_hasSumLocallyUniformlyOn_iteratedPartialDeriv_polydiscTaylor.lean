-- Prove2me | Theorems.hex_f1.hex_ce.Thm_SeveralComplexVariables_hasSumLocallyUniformlyOn_iteratedPartialDeriv_polydiscTaylor
-- name    : SeveralComplexVariables.hasSumLocallyUniformlyOn_iteratedPartialDeriv_polydiscTaylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:21:53.135697+00:00
-- url     : https://prove2.me/theorems/f1cea851-7fbc-4c9a-bd25-5ca23fed77bd
-- title:
--   Several Complex Variables: has Sum Locally Uniformly On iterated Partial Deriv polydisc Taylor
-- statement:
--   Any mixed derivative of the separate-radius Taylor expansion is obtained by termwise
--   differentiation, with locally uniform convergence on the full open polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L294-L310
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L294-L310

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_1a.hex_b5.Thm_HasSumLocallyUniformlyOn_iteratedPartialDeriv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.hasSumLocallyUniformlyOn_iteratedPartialDeriv_polydiscTaylor
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ}
    (hR : ∀ i, 0 < R i) (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) (is : List (Fin d)) :
    HasSumLocallyUniformlyOn
      (fun m : Fin d → ℕ => iteratedPartialDeriv is
        (fun h => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m))
      (iteratedPartialDeriv is (fun h => f (c + h))) (polydiscWithRadii 0 R) := by sorry
