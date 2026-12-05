-- Prove2me | solution 1 for Nonadditivity.PrincipalMinor.simultaneous_nullity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:15.739684+00:00
-- url     : https://prove2.me/submissions/c9b32b26-2a1c-46f9-b837-b86f2ada1995

import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Theorems.hex_f5.hex_e2.Thm_Nonadditivity_PrincipalMinor_pivot_fraction
import Theorems.hex_27.hex_f2.Thm_Nonadditivity_PrincipalMinor_pivots_of_large_rad

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/
noncomputable section
namespace Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

















private theorem unionMass {α F : Type*} [DecidableEq F] (C : ℝ) (hC : 0 ≤ C)
    (A : Finset α) (X : α → Finset F) {r : ℝ}
      (h : ∀ a ∈ A, ((X a).card : ℝ)/C ≤ r) :
      ((A.biUnion X).card : ℝ)/C ≤ A.card*r := by
  calc
      _ ≤ (↑(∑ a ∈ A, (X a).card) : ℝ)/C := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le (s:=A) (t:=X)) hC
      _ = ∑ a ∈ A, ((X a).card:ℝ)/C := by rw [Nat.cast_sum,sum_div]
      _ ≤ ∑ _a ∈ A, r := sum_le_sum h
      _ = _ := by simp



end Nonadditivity.PrincipalMinor

end

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/

open Nonadditivity
open Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

theorem solution [Fintype K] (k : ℕ) (h₂ : (2:K) ≠ 0) :
    ∃ G : Finset (UpperPairs ι → K),
      (Gᶜ.card : ℝ) / Fintype.card (UpperPairs ι → K) ≤
        (8:ℝ)^(Fintype.card ι)/(Fintype.card K : ℝ)^(k*k) ∧
      ∀ J ∈ G, ∀ s : Finset ι, Module.finrank K (restrictedRad J s) < 2*k := by
  classical
  let F := UpperPairs ι → K
  let C : ℝ := Fintype.card F
  let P : ℝ := Fintype.card K
  let n := Fintype.card ι
  let valid (s : Finset ι) := univ.filter (fun ab : Finset s × Finset s =>
    Disjoint ab.1 ab.2 ∧ ab.1.card=k ∧ ab.2.card=k)
  let hits (s : Finset ι) (ab : Finset s × Finset s) : Finset F :=
    univ.filter fun J => HasPivots J s ab.1 ab.2
  let bad (s : Finset ι) := (valid s).biUnion (hits s)
  let allbad := univ.biUnion bad
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have localMass (s : Finset ι) : ((bad s).card : ℝ)/C ≤ (4:ℝ)^n*(1/P^(k*k)) := by
    have single (ab : Finset s × Finset s) (hab : ab ∈ valid s) :
        ((hits s ab).card:ℝ)/C ≤ 1/P^(k*k) := by
      obtain ⟨hd,ha,hb⟩ := (mem_filter.mp hab).2
      have hx := pivot_fraction (K:=K) hd h₂
      rw [ha,hb] at hx
      exact hx
    have size : (valid s).card ≤ 4^n := by
      calc
        _ ≤ Fintype.card (Finset s × Finset s) := (valid s).card_le_univ
        _ = 4^s.card := by simp [Fintype.card_finset, ← mul_pow]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) s.card_le_univ
    have size' : ((valid s).card:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast size
    have first := unionMass C hC (valid s) (hits s) (r:=1/P^(k*k)) single
    have second := mul_le_mul_of_nonneg_right size' (show 0 ≤ 1/P^(k*k) by positivity)
    exact first.trans second
  refine ⟨allbadᶜ,?_,?_⟩
  · rw [compl_compl]
    change ((allbad.card:ℝ)/C) ≤ (8:ℝ)^n/P^(k*k)
    have first := unionMass C hC (univ : Finset (Finset ι)) bad (r:=(4:ℝ)^n*(1/P^(k*k)))
      (fun s _ => localMass s)
    have factor : ((univ : Finset (Finset ι)).card:ℝ) * ((4:ℝ)^n*(1/P^(k*k))) =
        (8:ℝ)^n/P^(k*k) := by
      norm_num [Fintype.card_finset,n, ← mul_assoc, ← mul_pow,div_eq_mul_inv]
    exact first.trans_eq factor
  · intro J hJ s
    by_contra! h
    obtain ⟨a,b,hab,ha,hb,hp⟩ := pivots_of_large_rad J s k h
    exact mem_compl.mp hJ (mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr
      ⟨(a,b), mem_filter.mpr ⟨mem_univ _,hab,ha,hb⟩, mem_filter.mpr ⟨mem_univ _,hp⟩⟩⟩)
