-- Prove2me | solution 1 for ErdosProblems.Erdos269.PaperCompleteR20.triangleLogPoint_eq_log
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T18:24:02.362714+00:00
-- url     : https://prove2.me/submissions/7cf8cb8a-9030-4674-bafe-6b3eb4db0e15

import Definitions.hex_0f.hex_6b.Def_ErdosProblems_Erdos269_BoundedRadixTailEscape
import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Definitions.hex_df.hex_f9.Def_ErdosProblems_Erdos269_DyadicBlockMassIdentity
import Definitions.hex_9f.hex_10.Def_ErdosProblems_Erdos269_DyadicBlockThresholdPartition
import Definitions.hex_c3.hex_f4.Def_ErdosProblems_Erdos269_DyadicOrderedTailRecurrence
import Definitions.hex_a8.hex_a1.Def_ErdosProblems_Erdos269_DyadicShellSummability
import Definitions.hex_08.hex_81.Def_ErdosProblems_Erdos269_PaperCompleteR20_LiteralTriangle
import Definitions.hex_7c.hex_e1.Def_ErdosProblems_Erdos269_PaperCompleteR20_LiteralTriangleReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact logarithmic coordinates and the paper's rectangle lower bound. -/

namespace ErdosProblems.Erdos269.PaperCompleteR20
open scoped BigOperators
end ErdosProblems.Erdos269.PaperCompleteR20

open scoped BigOperators
open ErdosProblems in
open ErdosProblems.Erdos269 in
open ErdosProblems.Erdos269.PaperCompleteR20 in
theorem solution (v : ℕ × ℕ) :
    triangleLogPoint v = Real.logb 2 (triangleOddPart v) := by
  simp only [triangleLogPoint, triangleOddPart, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
