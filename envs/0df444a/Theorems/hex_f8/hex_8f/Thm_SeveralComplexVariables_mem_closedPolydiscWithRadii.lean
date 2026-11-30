-- Prove2me | Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
-- name    : SeveralComplexVariables.mem_closedPolydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:42.781802+00:00
-- url     : https://prove2.me/theorems/f88f611f-3bc0-4243-9c51-e64f81c12529
-- title:
--   Several Complex Variables: mem closed Polydisc With Radii
-- statement:
--   Membership in a closed polydisc is a coordinatewise weak distance bound.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L48-L50
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L48-L50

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

theorem SeveralComplexVariables.mem_closedPolydiscWithRadii {ι : Type*} {c z : ι → ℂ} {r : ι → ℝ} :
    z ∈ closedPolydiscWithRadii c r ↔ ∀ i, dist (z i) (c i) ≤ r i := by sorry
