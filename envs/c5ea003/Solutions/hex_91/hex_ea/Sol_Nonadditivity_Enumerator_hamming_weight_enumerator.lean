-- Prove2me | solution 1 for Nonadditivity.Enumerator.hamming_weight_enumerator
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:22.128755+00:00
-- url     : https://prove2.me/submissions/dc388290-60df-4787-b227-8b152d8f3803

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import Theorems.hex_e9.hex_bb.Thm_Nonadditivity_Enumerator_two_information_sets

/-! # Hamming weight enumerators with two disjoint information sets

In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
Restriction to either of two disjoint coordinate bases parametrizes the code.
We construct the two information sets using opposite echelon orders. The
weighted counting argument also applies to nonlinear codes with these bijections.
-/

open Nonadditivity
open Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]

theorem solution {b : ℕ} [Zero α] [DecidableEq α]
    (c : M → Fin (2 * b) → α) (A B : Finset (Fin (2 * b))) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ m, z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card) ≤
      (1 + ((Fintype.card α : ℝ) - 1) * z ^ 2) ^ b := by
  classical
  let g (x : α) : ℝ := if x = 0 then 1 else z
  have hg0 (x : α) : 0 ≤ g x := by dsimp [g]; split <;> positivity
  have hg1 (x : α) : g x ≤ 1 := by dsimp [g]; split <;> simp_all
  have hpow (m : M) : (∏ i, g (c m i)) = z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card := by
    rw [← Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    simp [g]
  have hsum : (∑ x : α, g x ^ 2) = 1 + ((Fintype.card α : ℝ) - 1) * z ^ 2 := by
    calc
      _ = ∑ x : α, (z ^ 2 + if x = 0 then 1 - z ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp_all [g]
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hbound := two_information_sets c A B hdis hcard hA hB g hg0 hg1
  simp_rw [hpow, hsum] at hbound
  refine hbound.trans (pow_le_pow_right₀ ?_ ?_)
  · have hpos : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
    nlinarith [sq_nonneg z, mul_nonneg (sub_nonneg.mpr hpos) (sq_nonneg z)]
  · have hsize := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin, ← hcard] at hsize
    omega
