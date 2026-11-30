-- Prove2me | Theorems.hex_de.hex_bc.Thm_SeveralComplexVariables_torusMap_mem_closedPolydiscWithRadii
-- name    : SeveralComplexVariables.torusMap_mem_closedPolydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:25:45.336968+00:00
-- url     : https://prove2.me/theorems/debcd96b-8628-4c8b-911f-6742c7d78458
-- title:
--   Several Complex Variables: torus Map mem closed Polydisc With Radii
-- statement:
--   A torus with nonnegative radii belongs to its closed polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L107-L111
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L107-L111

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.torusMap_mem_closedPolydiscWithRadii {n : ℕ} {c : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (θ : Fin n → ℝ) :
    torusMap c r θ ∈ closedPolydiscWithRadii c r := by sorry
