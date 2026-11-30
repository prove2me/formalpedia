-- Prove2me | Theorems.hex_f3.hex_0d.Thm_SeveralComplexVariables_summable_norm_pi_geometric
-- name    : SeveralComplexVariables.summable_norm_pi_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:17.25103+00:00
-- url     : https://prove2.me/theorems/f30dda38-298e-4a03-8f30-e0bfc30d15f7
-- title:
--   Several Complex Variables: summable norm pi geometric
-- statement:
--   Absolute summability of a finite product of geometric series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L65-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L65-L83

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

theorem SeveralComplexVariables.summable_norm_pi_geometric {K : Type*} [NormedCommRing K]
    {d : ℕ} (x : Fin d → K) (hx : ∀ i, ‖x i‖ < 1) :
    Summable fun m : Fin d → ℕ => ‖∏ i, x i ^ m i‖ := by sorry
