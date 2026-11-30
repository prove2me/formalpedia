-- Prove2me | solution 1 for ErdosProblems.Erdos269.PaperCompleteR20.realSmoothExponentShell_card_le_dropThird
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T22:39:27.301737+00:00
-- url     : https://prove2.me/submissions/586dc0e7-ad28-4a57-b86e-c6862816f2b0

import Definitions.hex_0f.hex_6b.Def_ErdosProblems_Erdos269_BoundedRadixTailEscape
import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Definitions.hex_df.hex_f9.Def_ErdosProblems_Erdos269_DyadicBlockMassIdentity
import Definitions.hex_9f.hex_10.Def_ErdosProblems_Erdos269_DyadicBlockThresholdPartition
import Definitions.hex_c3.hex_f4.Def_ErdosProblems_Erdos269_DyadicOrderedTailRecurrence
import Definitions.hex_a8.hex_a1.Def_ErdosProblems_Erdos269_DyadicShellSummability
import Definitions.hex_62.hex_7a.Def_ErdosProblems_Erdos269_IntegralBranchExtinction
import Definitions.hex_b0.hex_ec.Def_ErdosProblems_Shared_IrrationalRotationStaircase
import Definitions.hex_90.hex_61.Def_ErdosProblems_Erdos269_KernelCarryRank
import Definitions.hex_19.hex_32.Def_ErdosProblems_Erdos269_RealCutoffR10
import Definitions.hex_13.hex_b0.Def_ErdosProblems_Erdos269_PaperCompleteR20_RealCutoffs
import Theorems.hex_70.hex_89.Thm_ErdosProblems_Erdos269_PaperCompleteR20_exponent_unique_in_real_short_interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PaperR10
end PaperR10

/-!
# Literal real cutoffs for the Erdős 269 paper

The paper quantifies its prefix cutoffs and shell endpoints over the reals.
This module transports the existing natural-cutoff arithmetic through
`Nat.floor` and proves the short-shell injection directly for real endpoints.
-/

namespace ErdosProblems.Erdos269.PaperCompleteR20
open Finset
open scoped BigOperators

noncomputable section

open PaperR10
end
end ErdosProblems.Erdos269.PaperCompleteR20

open Finset
open scoped BigOperators
open PaperR10
open ErdosProblems in
open ErdosProblems.Erdos269 in
open ErdosProblems.Erdos269.PaperCompleteR20 in
open ErdosProblems.Erdos269.PaperR10 in
theorem solution
    {p q r hp hq hr : ℕ} {lo hi : ℝ}
    (hrPos : 0 < r) (hwidth : hi ≤ (r : ℝ) * lo) :
    (realSmoothExponentShell p q r lo hi hp hq hr).card ≤
      (hp + 1) * (hq + 1) := by
  classical
  let target := (range (hp + 1)).product (range (hq + 1))
  have hcard :
      (realSmoothExponentShell p q r lo hi hp hq hr).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn
      (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) ?_ ?_
    · intro e he
      rcases e with ⟨a, b, c⟩
      simp only [Finset.mem_coe, realSmoothExponentShell, Finset.mem_filter] at he
      have houter := Finset.mem_product.mp he.1
      have hinner := Finset.mem_product.mp houter.2
      exact Finset.mem_product.mpr ⟨houter.1, hinner.1⟩
    · intro e₁ he₁ e₂ he₂ hproj
      rcases e₁ with ⟨a₁, b₁, c₁⟩
      rcases e₂ with ⟨a₂, b₂, c₂⟩
      simp only [Prod.mk.injEq] at hproj
      rcases hproj with ⟨rfl, rfl⟩
      simp only [Finset.mem_coe, realSmoothExponentShell, Finset.mem_filter] at he₁ he₂
      have hw : 0 ≤ (p : ℝ) ^ a₁ * (q : ℝ) ^ b₁ := by positivity
      have hc : c₁ = c₂ := exponent_unique_in_real_short_interval
        hrPos hw hwidth
        (by simpa [smooth3Val, Nat.cast_mul, Nat.cast_pow, mul_assoc,
          mul_comm, mul_left_comm] using he₁.2.1)
        (by simpa [smooth3Val, Nat.cast_mul, Nat.cast_pow, mul_assoc,
          mul_comm, mul_left_comm] using he₁.2.2)
        (by simpa [smooth3Val, Nat.cast_mul, Nat.cast_pow, mul_assoc,
          mul_comm, mul_left_comm] using he₂.2.1)
        (by simpa [smooth3Val, Nat.cast_mul, Nat.cast_pow, mul_assoc,
          mul_comm, mul_left_comm] using he₂.2.2)
      simp [hc]
  simpa [target] using hcard
