-- Prove2me | solution 1 for ContinuousRectangleTilings.projectedPhaseInputs_of_collectorForeign
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:15:30.594855+00:00
-- url     : https://prove2.me/submissions/9a67ff20-ae34-4140-9301-491845047228

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_e8.hex_8c.Def_RectangleTilingsCollectorPhaseForeignRegistry
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}







theorem HalfOpenLatticeBox.IsNestedIn.reindex {A B : HalfOpenLatticeBox n}
    (h : A.IsNestedIn B) (e : Fin m ≃ Fin n) :
    (A.reindex e).IsNestedIn (B.reindex e) := fun j => h (e j)

theorem HalfOpenLatticeBox.SeparatedBy.reindex {A B : HalfOpenLatticeBox n} {g : ℤ}
    (h : A.SeparatedBy B g) (e : Fin m ≃ Fin n) :
    (A.reindex e).SeparatedBy (B.reindex e) g := by
  obtain ⟨j, hJ⟩ := h
  refine ⟨e.symm j, ?_⟩
  simpa [HalfOpenLatticeBox.reindex] using hJ





end ContinuousRectangleTilings

end

/-! Register the original reserved continuing boxes and all original terminal keys
in a collector phase in its normal-first projected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical









theorem projectedPhaseInputs_of_collectorForeign_p2mProof_c352640cb7d3 {κ ι τ : Type} [Fintype κ]
    (A : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (T : Finset τ)
    (ends : τ → HalfOpenLatticeBox 3) (endNormal : τ → Fin 3)
    (axis : Fin 3) (e : Fin 3 ≃ Fin 3) (he : e 0 = axis)
    (own helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3)
    (M fine minimum oldBound rodBound earlyGap : ℕ) (guard width height : ℤ)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (hHeight : height ≤ hi - lo) (hWidth : ∀ j ≠ axis, width ≤ A.upper j - A.lower j)
    (hNest : ∀ i, (raw i).IsNestedIn A)
    (hRawWidth : ∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
      (raw i).upper j - (raw i).lower j ≤ (oldBound : ℤ))
    (hRawWalls : ∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
      ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j))
    (hRawPair : Pairwise fun i j => (raw i).SeparatedBy (raw j) guard)
    (hOldE : ∀ i q, q ∈ I → (raw i).SeparatedBy (E q) guard)
    (hOldEnd : ∀ i b, b ∈ T → (raw i).SeparatedBy (ends b) guard)
    (hE : ∀ q ∈ I, (E q).IsNestedIn A) (hEnd : ∀ b ∈ T, (ends b).IsNestedIn A)
    (hEWidth : ∀ q ∈ I, ∀ j ≠ own q, (E q).upper j - (E q).lower j ≤ (rodBound : ℤ))
    (hEndWidth : ∀ b ∈ T, ∀ j, j ≠ endNormal b → (ends b).upper j - (ends b).lower j ≤ (rodBound : ℤ))
    (hEWalls : ∀ q ∈ I, ∀ j ≠ own q, A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (E q).lower j ∧
      (E q).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hEndWalls : ∀ b ∈ T, ∀ j, j ≠ endNormal b → A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (ends b).lower j ∧
      (ends b).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hPeriod : ∀ q ∈ I, helper q ≠ axis ∧ (M : ℤ) ∣ (E q).upper (helper q) - (E q).lower (helper q))
    (hPair : (I : Set ι).Pairwise fun i j => (E i).SeparatedBy (E j) 1)
    (hGrid : ∀ q ∈ I, ∀ j ≠ axis,
      (E q).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (E q).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine)
    (hShape : ∀ q ∈ I,
      (((E q).upper axis ≤ A.lower axis ∨ lo ≤ (E q).lower axis) ∨
        (E q).lower axis ≤ A.lower axis ∧ lo ≤ (E q).upper axis) ∧
      (((E q).upper axis ≤ hi ∨ A.upper axis ≤ (E q).lower axis) ∨
        (E q).lower axis ≤ hi ∧ A.upper axis ≤ (E q).upper axis)) :
    ProjectedPhaseInputs (A.reindex e) (fun i => (raw i).reindex e) (I.disjSum T) (I.disjSum ∅)
      (collectorPhaseForeign e E ends) (collectorPhaseForeignNormal e own endNormal)
      (Sum.elim (fun q => e.symm (helper q)) (fun _ => 0))
      lo hi (fun j => grid (e j)) M fine minimum oldBound rodBound earlyGap guard width height := by
  have h0 : e.symm axis = 0 := by rw [← he, Equiv.symm_apply_apply]
  have hs (j : Fin 2) : e j.succ ≠ axis := fun h => j.succ_ne_zero (e.injective (h.trans he.symm))
  refine ⟨fun j => hOrder (e j), ?_, ?_, hPhase, hHeight, ?_, fun i => (hNest i).reindex e,
    fun i j => hRawWidth i (e j), fun i j => hRawWalls i (e j), fun _ _ hij => (hRawPair hij).reindex e,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change A.lower (e 0) ≤ lo
    rwa [he]
  · change hi ≤ A.upper (e 0)
    rwa [he]
  · intro j
    exact hWidth (e j.succ) (hs j)
  · intro i q hq
    cases q with
    | inl q => exact (hOldE i q (Finset.inl_mem_disjSum.mp hq)).reindex e
    | inr b => exact (hOldEnd i b (Finset.inr_mem_disjSum.mp hq)).reindex e
  · intro q hq
    cases q with
    | inl q => exact (hE q (Finset.inl_mem_disjSum.mp hq)).reindex e
    | inr b => exact (hEnd b (Finset.inr_mem_disjSum.mp hq)).reindex e
  · intro q hq j hj
    cases q with
    | inl q =>
      exact hEWidth q (Finset.inl_mem_disjSum.mp hq) (e j)
        (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
    | inr b => exact hEndWidth b (Finset.inr_mem_disjSum.mp hq) (e j) (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
  · intro q hq j hj
    cases q with
    | inl q =>
      exact hEWalls q (Finset.inl_mem_disjSum.mp hq) (e j)
        (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
    | inr b => exact hEndWalls b (Finset.inr_mem_disjSum.mp hq) (e j) (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
  · intro q hq
    cases q with
    | inl q => exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hq)
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq
    cases q with
    | inl q =>
      have h := hPeriod q (Finset.inl_mem_disjSum.mp hq)
      refine ⟨fun hEq => h.1 (by
        change e.symm (helper q) = 0 at hEq
        rw [← e.apply_symm_apply (helper q), hEq, he]), ?_⟩
      change (M : ℤ) ∣ (E q).upper (e (e.symm (helper q))) - (E q).lower (e (e.symm (helper q)))
      simpa only [Equiv.apply_symm_apply] using h.2
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq r hr hneq
    cases q with
    | inl q =>
      cases r with
      | inl r =>
        exact ((hPair (Finset.inl_mem_disjSum.mp hq) (Finset.inl_mem_disjSum.mp hr)
          (fun h => hneq (congrArg Sum.inl h))).reindex e).disjoint_finsetCells (by decide)
      | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hr)).elim
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq j
    cases q with
    | inl q => exact hGrid q (Finset.inl_mem_disjSum.mp hq) (e j.succ) (hs j)
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq
    cases q with
    | inl q =>
      dsimp only [collectorPhaseForeign, Sum.elim_inl, HalfOpenLatticeBox.reindex, reindexSite_apply]
      rw [he]
      exact hShape q (Finset.inl_mem_disjSum.mp hq)
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.projectedPhaseInputs_of_collectorForeign_p2mProof_c352640cb7d3 := @ContinuousRectangleTilings.projectedPhaseInputs_of_collectorForeign_p2mProof_c352640cb7d3
