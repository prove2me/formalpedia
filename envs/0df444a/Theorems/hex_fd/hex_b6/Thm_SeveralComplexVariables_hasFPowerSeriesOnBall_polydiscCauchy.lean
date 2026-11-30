-- Prove2me | Theorems.hex_fd.hex_b6.Thm_SeveralComplexVariables_hasFPowerSeriesOnBall_polydiscCauchy
-- name    : SeveralComplexVariables.hasFPowerSeriesOnBall_polydiscCauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:31.170341+00:00
-- url     : https://prove2.me/theorems/fdb64db8-2eb7-52ee-ad5c-7cd29d27316d
-- title:
--   Several Complex Variables: has FPower Series On Ball polydisc Cauchy
-- statement:
--   A continuous, separately analytic function on a closed polydisc is represented on the
--   concentric polydisc of half the radius by its multivariable Cauchy series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L614-L624
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L614-L624

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.hasFPowerSeriesOnBall_polydiscCauchy {d : ℕ}
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasFPowerSeriesOnBall f (polydiscCauchySeries f c R) c
      (ENNReal.ofReal (R / 2)) := by sorry
