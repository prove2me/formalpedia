-- Prove2me | solution 1 for ErdosProblems.Erdos269.PaperCompleteR20.literal_triangle_whole
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T20:33:08.274582+00:00
-- url     : https://prove2.me/submissions/870b33d9-f41c-4f0f-b277-6fddeeba9691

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
import Theorems.hex_6e.hex_61.Thm_ErdosProblems_Erdos269_PaperCompleteR20_mem_literalTriangle_iff
import Theorems.hex_3e.hex_e2.Thm_ErdosProblems_Erdos269_PaperCompleteR20_triangleLogPoint_eq_log
import Theorems.hex_67.hex_3a.Thm_ErdosProblems_Erdos269_PaperCompleteR20_literalTriangleWeight_eq_logWeight
import Theorems.hex_d1.hex_51.Thm_ErdosProblems_Erdos269_PaperCompleteR20_actual_numerator_eq_logarithmic_triangle
import Theorems.hex_53.hex_62.Thm_ErdosProblems_Erdos269_PaperCompleteR20_literalTriangleWeight_four_values
import Theorems.hex_95.hex_38.Thm_ErdosProblems_Erdos269_PaperCompleteR20_triangle_card_le_actual_numerator
import Theorems.hex_8f.hex_f3.Thm_ErdosProblems_Erdos269_PaperCompleteR20_actual_numerator_two_sided_quadratic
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









theorem mem_literalTriangle_log_iff {a : ℕ} {v : ℕ × ℕ} :
    v ∈ literalTriangle a ↔ triangleLogPoint v < (a : ℝ) + 1 := by
  rw [mem_literalTriangle_iff, triangleLogPoint_eq_log]
  have hm : (0 : ℝ) < triangleOddPart v := by unfold triangleOddPart; positivity
  have h := Real.logb_lt_iff_lt_rpow (y := (a : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hm
  rw [show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast] at h
  exact (by exact_mod_cast h.symm)



















theorem triangle_rectangle_subset (a : ℕ) :
    (Finset.range (triangleRectangleSide a 3)).product
      (Finset.range (triangleRectangleSide a 5)) ⊆ literalTriangle a := by
  intro v hv
  rcases Finset.mem_product.mp hv with ⟨hj, hk⟩
  have h3 := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
  have h5 := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 5)
  have hjn : v.1 ≤ ⌊(a : ℝ) / (2 * Real.logb 2 3)⌋₊ := by
    have := Finset.mem_range.mp hj
    simp only [triangleRectangleSide, Nat.cast_ofNat] at this
    omega
  have hkn : v.2 ≤ ⌊(a : ℝ) / (2 * Real.logb 2 5)⌋₊ := by
    have := Finset.mem_range.mp hk
    simp only [triangleRectangleSide, Nat.cast_ofNat] at this
    omega
  have hjR := (Nat.le_floor_iff (by positivity : 0 ≤ (a : ℝ) / (2 * Real.logb 2 3))).mp hjn
  have hkR := (Nat.le_floor_iff (by positivity : 0 ≤ (a : ℝ) / (2 * Real.logb 2 5))).mp hkn
  have hjb := (le_div_iff₀ (by positivity : 0 < 2 * Real.logb 2 3)).mp hjR
  have hkb := (le_div_iff₀ (by positivity : 0 < 2 * Real.logb 2 5)).mp hkR
  apply mem_literalTriangle_log_iff.mpr
  unfold triangleLogPoint
  nlinarith

theorem triangle_rectangle_lower_bound (a : ℕ) :
    triangleRectangleSide a 3 * triangleRectangleSide a 5 ≤ dyadicOrderedBlockDigit235 a := by
  have h := (Finset.card_le_card (triangle_rectangle_subset a)).trans
    (triangle_card_le_actual_numerator a)
  have hc : ((Finset.range (triangleRectangleSide a 3)).product
      (Finset.range (triangleRectangleSide a 5))).card =
      triangleRectangleSide a 3 * triangleRectangleSide a 5 := by
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
  exact hc ▸ h





theorem triangleQuadraticDenominator_pos : 0 < triangleQuadraticDenominator := by
  have h3 := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
  have h5 := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 5)
  unfold triangleQuadraticDenominator
  positivity



theorem actual_numerator_unbounded (M : ℝ) : ∃ a : ℕ, M < dyadicOrderedBlockDigit235 a := by
  obtain ⟨a, ha⟩ := exists_nat_gt (M * triangleQuadraticDenominator)
  refine ⟨a, ?_⟩
  have hb := (div_le_iff₀ triangleQuadraticDenominator_pos).mp
    (actual_numerator_two_sided_quadratic a).1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h : M * triangleQuadraticDenominator <
      (dyadicOrderedBlockDigit235 a : ℝ) * triangleQuadraticDenominator := by nlinarith
  exact (mul_lt_mul_iff_left₀ triangleQuadraticDenominator_pos).mp h
end ErdosProblems.Erdos269.PaperCompleteR20

open scoped BigOperators
open ErdosProblems in
open ErdosProblems.Erdos269 in
open ErdosProblems.Erdos269.PaperCompleteR20 in
theorem solution :
    (∀ a, dyadicOrderedBlockDigit235 a = ∑ v ∈ literalTriangle a, literalLogWeight a v) ∧
    (∀ a v, v ∈ literalTriangle a →
      literalLogWeight a v = 1 ∨ literalLogWeight a v = 3 ∨
      literalLogWeight a v = 5 ∨ literalLogWeight a v = 15) ∧
    (∀ a, triangleRectangleSide a 3 * triangleRectangleSide a 5 ≤ dyadicOrderedBlockDigit235 a) ∧
    (∀ a : ℕ, (a + 1 : ℝ) ^ 2 / triangleQuadraticDenominator ≤ dyadicOrderedBlockDigit235 a ∧
      (dyadicOrderedBlockDigit235 a : ℝ) ≤ 15 * (a + 1 : ℝ) ^ 2) ∧
    (∀ M : ℝ, ∃ a : ℕ, M < dyadicOrderedBlockDigit235 a) := by
  refine ⟨actual_numerator_eq_logarithmic_triangle, ?_, triangle_rectangle_lower_bound,
    actual_numerator_two_sided_quadratic, actual_numerator_unbounded⟩
  intro a v hv
  rw [← literalTriangleWeight_eq_logWeight hv]
  exact literalTriangleWeight_four_values hv
