-- Prove2me | solution 1 for Nonadditivity.RandomForm.surviving_array_weight
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:34.812729+00:00
-- url     : https://prove2.me/submissions/9ccb0e88-6170-4c7c-8de4-3b8866578f72

import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import Theorems.hex_91.hex_ea.Thm_Nonadditivity_Enumerator_hamming_weight_enumerator
import Theorems.hex_0b.hex_1d.Thm_Nonadditivity_Enumerator_wordFormMatrix_eval

/-! # Hamming weight enumerators with two disjoint information sets

In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
Restriction to either of two disjoint coordinate bases parametrizes the code.
We construct the two information sets using opposite echelon orders. The
weighted counting argument also applies to nonlinear codes with these bijections.
-/

namespace Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]







section Isotropic
noncomputable section

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]









private theorem mem_pivotPositions (M : Submodule K (ι → K)) (i : ι) :
    i ∈ Nonadditivity.Enumerator.pivotPositions M ↔ ∃ x : M, x.val i ≠ 0 ∧ ∀ j < i, x.val j = 0 := by
  classical simp [Nonadditivity.Enumerator.pivotPositions]



private theorem pivotRestriction_bijective (M : Submodule K (ι → K)) :
    Function.Bijective (Nonadditivity.Enumerator.pivotRestriction M) := by
  classical
  have inj : Function.Injective (Nonadditivity.Enumerator.pivotRestriction M) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hx'
    have hne : (Finset.univ.filter (fun i => x.val i ≠ 0)).Nonempty := by
      by_contra! h
      apply hx'
      ext i
      by_contra bad
      exact (Finset.notMem_empty i) (h ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
    let s := Finset.univ.filter (fun i => x.val i ≠ 0)
    let i := s.min' hne
    have hi : x.val i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
    have hmin : ∀ j < i, x.val j = 0 := by
      intro j hj
      by_contra hn
      exact hj.not_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    have hmem := (mem_pivotPositions M i).mpr ⟨x, hi, hmin⟩
    exact hi (congrFun hx ⟨i, hmem⟩)
  let A := Nonadditivity.Enumerator.pivotPositions M
  have each (i : A) := (mem_pivotPositions M i.val).mp i.property
  choose v hv0 hvprev using each
  let P : Matrix A A K := Matrix.of (fun i j => (v i).val j)
  have htri : P.BlockTriangular id := by
    intro i j hji
    exact hvprev i j hji
  have hdet : P.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hv0 i
  have hlin : LinearIndependent K v :=
    LinearIndependent.of_comp (Nonadditivity.Enumerator.pivotRestriction M) (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  have hdim : Module.finrank K M = Module.finrank K (A → K) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    rw [Module.finrank_pi]
    exact hlin.fintype_card_le_finrank
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp inj⟩





private theorem wordUpper_vanishes (x y : ι → K) (hy : ∑ i, y i = 0)
    (hxy : (wordFormMatrix ι K).toBilin' x y = 0) :
    (Nonadditivity.Enumerator.wordUpper ι K).toBilin' x y = 0 := by
  have hone : (Matrix.of (fun (_ _ : ι) => (1 : K))).toBilin' x y = 0 := by
    simp [Matrix.toBilin'_apply, ← Finset.mul_sum, hy]
  simp [Nonadditivity.Enumerator.wordUpper, hxy, hone]

private theorem disjoint_pivots (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    Disjoint (Nonadditivity.Enumerator.pivotPositions M) (Nonadditivity.Enumerator.pivotPositions (ι := ιᵒᵈ) M) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨x, hx, hbefore⟩ := (mem_pivotPositions M s).mp hs
  obtain ⟨y, hy, hafter⟩ := (mem_pivotPositions (ι := ιᵒᵈ) M s).mp ht
  have lower {i j : ι} (hji : j < i) : Nonadditivity.Enumerator.wordUpper ι K i j = 0 := by
    simp [Nonadditivity.Enumerator.wordUpper, wordFormMatrix, hji, not_lt_of_gt hji]
  have term (i j : ι) : x.val i * Nonadditivity.Enumerator.wordUpper ι K i j * y.val j =
      if i = s then if j = s then x.val s * y.val s else 0 else 0 := by
    rcases lt_trichotomy i s with hi | rfl | hi
    · simp [hbefore i hi, hi.ne]
    · rcases lt_trichotomy j i with hj | rfl | hj
      · simp [lower hj, hj.ne]
      · simp [Nonadditivity.Enumerator.wordUpper, wordFormMatrix]
      · simp [hafter j hj, hj.ne']
    · by_cases hj : s < j
      · simp [hi.ne', hafter j hj]
      · simp [hi.ne', lower (lt_of_le_of_lt (le_of_not_gt hj) hi)]
  have hxy := wordUpper_vanishes x.val y.val (hclosed _ y.property)
    (hisotropic _ x.property _ y.property)
  simp_rw [Matrix.toBilin'_apply, term] at hxy
  simp [hx, hy] at hxy

/-- Two disjoint information sets exist for every isotropic zero-sum row
space of the word form. The left-to-right and right-to-left pivot sets
provide them simultaneously. -/
theorem isotropic_word_information_sets (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    ∃ A B : Finset ι, Disjoint A B ∧ A.card = B.card ∧
      Function.Bijective (fun (m : M) (i : A) => m.val i) ∧
      Function.Bijective (fun (m : M) (i : B) => m.val i) := by
  let A := Nonadditivity.Enumerator.pivotPositions M
  let B := Nonadditivity.Enumerator.pivotPositions (ι := ιᵒᵈ) M
  have ea := LinearEquiv.ofBijective (Nonadditivity.Enumerator.pivotRestriction M) (pivotRestriction_bijective M)
  have eb := LinearEquiv.ofBijective (Nonadditivity.Enumerator.pivotRestriction (ι := ιᵒᵈ) M)
    (pivotRestriction_bijective (ι := ιᵒᵈ) M)
  have hcard : A.card = B.card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using ea.finrank_eq.symm.trans eb.finrank_eq
  exact ⟨A, B, disjoint_pivots M hclosed hisotropic, hcard, pivotRestriction_bijective M,
    pivotRestriction_bijective (ι := ιᵒᵈ) M⟩

/-- The isotropic row enumerator used to bound the averaged even moment.
The zero-sum and alternating-form hypotheses hold on the surviving words. -/
theorem isotropic_word_enumerator {b : ℕ} [Fintype K] [DecidableEq K]
    (M : Submodule K (Fin (2 * b) → K)) [Fintype M]
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M,
      (∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0) = 0)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ x : M, z ^ (Finset.univ.filter (fun i => x.val i ≠ 0)).card) ≤
      (1 + ((Fintype.card K : ℝ) - 1) * z ^ 2) ^ b := by
  obtain ⟨A, B, hdis, hcard, hA, hB⟩ := isotropic_word_information_sets M hclosed
    (fun x hx y hy => (wordFormMatrix_eval x y).trans (hisotropic x hx y hy))
  exact hamming_weight_enumerator (fun (x : M) i => x.val i) A B hdis hcard hA hB z hz0 hz1

end
end Isotropic
end Nonadditivity.Enumerator

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/

noncomputable section
namespace Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]















/-- A space of words of length `t` is the span of `t` rows, allowing zero padding. -/
private theorem spanning_array {K : Type*} [Field K] {t : ℕ} (M : Submodule K (Fin t → K)) :
    ∃ X : Fin t → Fin t → K, Submodule.span K (Set.range X) = M := by
  let r := Module.finrank K M
  let v := Module.finBasis K M
  have hr : r ≤ t := by simpa [r] using M.finrank_le
  let X (i : Fin t) : Fin t → K := if h : i.val < r then (v ⟨i.val, h⟩).val else 0
  refine ⟨X, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    dsimp [X]
    split <;> simp_all
  · have hgen : Submodule.span K (Set.range (fun i => (v i).val)) = M := by
      change Submodule.span K (Set.range (M.subtype ∘ v)) = M
      rw [Set.range_comp, ← Submodule.map_span, v.span_eq, Submodule.map_subtype_top]
    rw [← hgen]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castLE hr, by simp [X]⟩

/-- At most `p^(t*t)` distinct subspaces of length-`t` words over a `p` element field. -/
theorem number_of_row_spaces {K : Type*} [Field K] [Fintype K] (t : ℕ)
    [Fintype (Submodule K (Fin t → K))] :
    Fintype.card (Submodule K (Fin t → K)) ≤ (Fintype.card K) ^ (t * t) := by
  classical
  have h := Fintype.card_le_of_surjective
    (fun X : Fin t → Fin t → K => Submodule.span K (Set.range X)) (spanning_array (t := t))
  simpa [Fintype.card_fun, Nat.pow_mul] using h

/-- Closure of the zero-sum and isotropy conditions under linear combinations of rows. -/
private theorem row_span_conditions {K : Type*} [Field K] {t m : ℕ}
    (X : Fin m → Fin t → K) (hc : ∀ i, ∑ s, X i s = 0)
    (hi : ∀ i j, (Enumerator.wordFormMatrix (Fin t) K).toBilin' (X i) (X j) = 0) :
    (∀ x ∈ Submodule.span K (Set.range X), ∑ s, x s = 0) ∧
    (∀ x ∈ Submodule.span K (Set.range X), ∀ y ∈ Submodule.span K (Set.range X),
      (Enumerator.wordFormMatrix (Fin t) K).toBilin' x y = 0) := by
  constructor
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hc i
    | zero => simp
    | add a b ha hb ia ib => simp [Finset.sum_add_distrib, ia, ib]
    | smul r a ha ia => simp [← Finset.mul_sum, ia]
  · intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem a b ha hb => obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact hi i j
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ ih jh | add_right _ _ _ _ _ _ ih jh => simp [ih, jh]
    | smul_left _ _ _ _ _ ih | smul_right _ _ _ _ _ ih => simp [ih]



end Nonadditivity.RandomForm

end

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/


open Nonadditivity
open Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]

theorem solution {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m b : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ X : Fin m → Fin (2*b) → K,
      if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, (∑ s, ∑ t,
        if s < t then X i s * X j t - X i t * X j s else 0) = 0) then
        ∏ i, z ^ (Finset.univ.filter (fun s => X i s ≠ 0)).card else 0) ≤
        (Fintype.card K : ℝ) ^ ((2*b)*(2*b)) * (1 + ((Fintype.card K : ℝ) - 1) * z^2) ^ (b*m) := by
  classical
  let V := Fin (2*b) → K
  let valid (M : Submodule K V) := (∀ x ∈ M, ∑ s, x s = 0) ∧
    ∀ x ∈ M, ∀ y ∈ M, (Enumerator.wordFormMatrix (Fin (2*b)) K).toBilin' x y = 0
  let Good := {M : Submodule K V // valid M}
  letI : Fintype (Submodule K V) := Fintype.ofFinite _
  letI : Fintype Good := Fintype.ofFinite _
  let w (x : V) := z ^ (Finset.univ.filter (fun s => x s ≠ 0)).card
  let base := 1 + ((Fintype.card K : ℝ) - 1) * z^2
  let f (M : Good) (x : V) := if x ∈ M.val then w x else 0
  have hw (M : Good) (x : V) : 0 ≤ f M x := by dsimp [f, w]; split <;> positivity
  have hrow (M : Good) : (∑ x : V, f M x) ≤ base^b := by
    letI : Fintype M.val := Fintype.ofFinite _
    have hsum : (∑ x : V, f M x) = ∑ x : M.val, w x.val := by
      change (∑ x : V, if x ∈ M.val then w x else 0) = _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) w
    rw [hsum]
    exact Enumerator.isotropic_word_enumerator M.val M.property.1
      (fun x hx y hy => (Enumerator.wordFormMatrix_eval x y).symm.trans (M.property.2 x hx y hy)) z hz0 hz1
  calc
    _ ≤ ∑ X : Fin m → V, ∑ M : Good, ∏ i, f M (X i) := by
      apply Finset.sum_le_sum
      intro X _
      split_ifs with hX
      · have hspan := row_span_conditions X hX.1 (fun i j =>
          (Enumerator.wordFormMatrix_eval (X i) (X j)).trans (hX.2 i j))
        let M : Good := ⟨Submodule.span K (Set.range X), hspan⟩
        have hmem (i : Fin m) : X i ∈ M.val := Submodule.subset_span ⟨i, rfl⟩
        have hsingle := Finset.single_le_sum (f := fun M : Good => ∏ i, f M (X i))
          (fun M _ => Finset.prod_nonneg (fun i _ => hw M _)) (Finset.mem_univ M)
        simpa only [f, hmem, if_true, w] using hsingle
      · exact Finset.sum_nonneg (fun M _ => Finset.prod_nonneg (fun i _ => hw M _))
    _ = ∑ M : Good, ∑ X : Fin m → V, ∏ i, f M (X i) := Finset.sum_comm
    _ ≤ ∑ _M : Good, (base^b)^m := by
      apply Finset.sum_le_sum
      intro M _
      rw [← Fintype.prod_sum (fun (_ : Fin m) x => f M x)]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => hw M x)) (hrow M) m)
    _ = (Fintype.card Good : ℝ) * base^(b*m) := by simp [pow_mul]
    _ ≤ _ := by
      have hcount : Fintype.card Good ≤ (Fintype.card K) ^ ((2*b)*(2*b)) :=
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (number_of_row_spaces (2*b))
      have hk : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
      have hb : 0 ≤ base := by dsimp [base]; nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg z)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hb _)
