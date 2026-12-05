-- Prove2me | solution 1 for Nonadditivity.Enumerator.two_information_sets
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:16:54.492475+00:00
-- url     : https://prove2.me/submissions/69294afb-8798-43f4-b161-a2a1abe59097

import Definitions.hex_7a.hex_94.Def_CapacityGap_Enumerator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Hamming weight enumerators with two disjoint information sets

In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
Restriction to either of two disjoint coordinate bases parametrizes the code.
We construct the two information sets using opposite echelon orders. The
weighted counting argument also applies to nonlinear codes with these bijections.
-/

namespace Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]

omit [Fintype ι] in
private theorem sum_on_information_set (c : M → ι → α) (A : Finset ι)
    (hA : Function.Bijective (fun m (i : A) => c m i)) (g : α → ℝ) :
    (∑ m, (∏ i ∈ A, g (c m i)) ^ 2) = (∑ a, g a ^ 2) ^ A.card := by
  classical
  let e : M ≃ (A → α) := Equiv.ofBijective _ hA
  calc
    _ = ∑ m, ∏ i : A, g ((e m) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.prod_pow]
      congr 1
      exact (Finset.prod_coe_sort A (f := fun i => g (c m i))).symm
    _ = ∑ x : A → α, ∏ i : A, g (x i) ^ 2 :=
      e.sum_comp (fun x : A → α => ∏ i : A, g (x i) ^ 2)
    _ = ∏ _i : A, ∑ a, g a ^ 2 := (Fintype.prod_sum (fun (_ : A) (a : α) => g a ^ 2)).symm
    _ = _ := by simp





section Isotropic
noncomputable section

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]



























end
end Isotropic
end Nonadditivity.Enumerator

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

theorem solution (c : M → ι → α) (A B : Finset ι) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (g : α → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    (∑ m, ∏ i, g (c m i)) ≤ (∑ a, g a ^ 2) ^ A.card := by
  classical
  let f (I : Finset ι) (m : M) := ∏ i ∈ I, g (c m i)
  have hdrop (m : M) : (∏ i, g (c m i)) ≤ f A m * f B m := by
    change _ ≤ (∏ i ∈ A, g (c m i)) * ∏ i ∈ B, g (c m i)
    rw [← Finset.prod_union hdis]
    exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
      (fun i _ => hg0 _) (fun i _ _ => hg1 _)
  refine (Finset.sum_le_sum (fun m _ => hdrop m)).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f A) (f B)
  have h₁ := sum_on_information_set c A hA g
  have h₂ := sum_on_information_set c B hB g
  change (∑ m, f A m ^ 2) = _ at h₁
  change (∑ m, f B m ^ 2) = _ at h₂
  rw [h₁, h₂, ← hcard, ← sq] at hcs
  exact le_of_sq_le_sq hcs (by positivity)
