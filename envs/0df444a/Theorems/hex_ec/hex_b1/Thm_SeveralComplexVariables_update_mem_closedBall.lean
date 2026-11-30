-- Prove2me | Theorems.hex_ec.hex_b1.Thm_SeveralComplexVariables_update_mem_closedBall
-- name    : SeveralComplexVariables.update_mem_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:42.928119+00:00
-- url     : https://prove2.me/theorems/ecb1831e-06d5-4c97-a61e-458246ec6686
-- title:
--   Several Complex Variables: update mem closed Ball
-- statement:
--   Updating one coordinate within its closed disc stays in the corresponding sup-norm ball.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean#L28-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean#L28-L34

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
set_option autoImplicit true
@[expose] public section
public section
open Complex Function Metric Set
open scoped Classical
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem SeveralComplexVariables.update_mem_closedBall {z : ι → ℂ} {i : ι} {w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hw : w ∈ closedBall (z i) r) : update z i w ∈ closedBall z r := by sorry
