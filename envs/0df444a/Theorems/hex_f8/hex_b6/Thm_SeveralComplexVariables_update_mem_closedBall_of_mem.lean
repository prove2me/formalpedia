-- Prove2me | Theorems.hex_f8.hex_b6.Thm_SeveralComplexVariables_update_mem_closedBall_of_mem
-- name    : SeveralComplexVariables.update_mem_closedBall_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:10.493053+00:00
-- url     : https://prove2.me/theorems/f8b6ef29-ac39-562c-8d22-0c0c0a672a2c
-- title:
--   Several Complex Variables: update mem closed Ball of mem
-- statement:
--   Updating a coordinate within its disc preserves a closed sup-norm ball.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L56-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L56-L63

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem SeveralComplexVariables.update_mem_closedBall_of_mem {c z : ι → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ closedBall c r) (i : ι) {w : ℂ} (hw : w ∈ closedBall (c i) r) :
    update z i w ∈ closedBall c r := by sorry
