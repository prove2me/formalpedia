-- Prove2me | solution 1 for Nonadditivity.PrincipalMinor.pivots_of_large_rad
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:54.120999+00:00
-- url     : https://prove2.me/submissions/1b1559f5-be85-4465-95c5-b72389d9906f

import Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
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

/-- Independent coordinate functionals of a subspace give an information set
whose size is its dimension. -/
theorem information_set (M : Submodule K (ι → K)) :
    ∃ A : Finset ι, A.card = Module.finrank K M ∧
      Function.Bijective (fun (x : M) (i : A) => x.val i) := by
  classical
  let e := LinearEquiv.ofBijective _ (pivotRestriction_bijective M)
  exact ⟨Nonadditivity.Enumerator.pivotPositions M, by simpa [Module.finrank_pi] using e.finrank_eq.symm,
    pivotRestriction_bijective M⟩











end
end Isotropic
end Nonadditivity.Enumerator

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/

open Nonadditivity
open Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in

theorem solution (J : UpperPairs ι → K) (s : Finset ι) (k : ℕ)
    (h : 2*k ≤ Module.finrank K (restrictedRad J s)) :
    ∃ a b : Finset s, Disjoint a b ∧ a.card=k ∧ b.card=k ∧ HasPivots J s a b := by
  classical
  obtain ⟨T,hT,_,honto⟩ := Enumerator.information_set (restrictedRad J s)
  obtain ⟨a,ha,ha'⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
  obtain ⟨b,hb,hb'⟩ := Finset.exists_subset_card_eq (show k ≤ (T \ a).card by
    rw [Finset.card_sdiff_of_subset ha]; omega)
  have hab : Disjoint a b := Finset.disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hb hi')).2 hi
  refine ⟨a,b,hab,ha',hb',?_⟩
  intro ⟨x,y⟩
  let z (i : T) : K := if hi : i.val ∈ a then x ⟨i.val,hi⟩
    else if hj : i.val ∈ b then y ⟨i.val,hj⟩ else 0
  obtain ⟨v,hv⟩ := honto z
  refine ⟨v, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · have hv' := congrFun hv ⟨i.val,ha i.property⟩
    simpa [z,i.property] using hv'
  · have hj : j.val ∉ a := fun h => Finset.disjoint_left.mp hab h j.property
    have hv' := congrFun hv ⟨j.val,(mem_sdiff.mp (hb j.property)).1⟩
    simpa [z,j.property,hj] using hv'
