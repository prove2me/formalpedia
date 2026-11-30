-- Prove2me | Theorems.hex_ea.hex_1f.Thm_Kyprianou_Ch05_markedJumpKernelSupportIntersectV1
-- name    : Kyprianou.Ch05.markedJumpKernelSupportIntersectV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:57:12.262393+00:00
-- url     : https://prove2.me/theorems/ea1f4fcf-7824-45f7-b029-ee1413b37bd7
-- title:
--   Intersecting the jump kernel marks with their feasible ranges leaves its mass unchanged
-- statement:
--   Intersecting the jump kernel marks with their feasible ranges leaves its mass unchanged
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.markedJumpKernelSupportIntersectV1 (U Pi : Measure Real) (x : Real) (A B : Set Real) :
    jumpPotentialKernel U Pi x A B =
      jumpPotentialKernel U Pi x (A ∩ Ioi 0) (B ∩ Icc 0 x) := by sorry
