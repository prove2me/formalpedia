-- Prove2me | solution 1 for ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.boundaryGaps_of_fatComplement
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:21:32.13107+00:00
-- url     : https://prove2.me/submissions/89e58c47-b779-4e3f-af66-ad1ed2316884

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_c7.hex_b0.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_boundaryGaps_of_fat_partition

/-! Read exact boundary margins from the full actual fat partition. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings





/-- A whole auxiliary primitive abuts an outside face or has an entire
minimum-width partition cell between its face and that boundary. -/
theorem AuxiliaryBasePrimitiveCover.boundaryGaps_of_fatComplement_p2mProof_f7f93dab7af0 {ι : Type*}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3)
    (M width bound : ℕ) (gap : ℤ) (hGap : 0 < gap)
    (hNest : ∀ p ∈ I, (H p).IsNestedIn B)
    (hWide : ∀ p ∈ I, ∀ j, gap ≤ (H p).upper j - (H p).lower j)
    (hApart : (I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells))
    (C : AuxiliaryBasePrimitiveCover M width bound (B.finsetCells \ I.biUnion fun p => (H p).finsetCells))
    (hFat : ∀ p j, gap ≤ (C.box p).upper j - (C.box p).lower j)
    (p : Fin C.count) (j : Fin 3) :
    ((C.box p).lower j = B.lower j ∨ gap ≤ (C.box p).lower j - B.lower j) ∧
      ((C.box p).upper j = B.upper j ∨ gap ≤ B.upper j - (C.box p).upper j) := by
  classical
  let J := I.disjSum (Finset.univ : Finset (Fin C.count))
  let F : ι ⊕ Fin C.count → HalfOpenLatticeBox 3 := Sum.elim H C.box
  let holes := I.biUnion fun p => (H p).finsetCells
  have hHoleSub : holes ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr (fun p hp => (hNest p hp).finsetCells_subset)
  have hCSub (p : Fin C.count) : (C.box p).finsetCells ⊆ B.finsetCells \ holes := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (C.box q).finsetCells) := Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)
      _ = _ := C.cover
  have hN (p : ι ⊕ Fin C.count) (hp : p ∈ J) : (F p).IsNestedIn B := by
    cases p with
    | inl p => exact hNest p (Finset.inl_mem_disjSum.mp hp)
    | inr p =>
      exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
        (fun j => sub_pos.mp (hGap.trans_le (hFat p j))) ((hCSub p).trans Finset.sdiff_subset)
  have hW (p : ι ⊕ Fin C.count) (hp : p ∈ J) (j : Fin 3) : gap ≤ (F p).upper j - (F p).lower j := by
    cases p with
    | inl p => exact hWide p (Finset.inl_mem_disjSum.mp hp) j
    | inr p => exact hFat p j
  have hCross (p : ι) (hp : p ∈ I) (q : Fin C.count) :
      Disjoint (H p).finsetCells (C.box q).finsetCells := by
    have hd : Disjoint holes (B.finsetCells \ holes) := Finset.sdiff_disjoint.symm
    exact hd.mono (Finset.subset_biUnion_of_mem (fun p => (H p).finsetCells) hp) (hCSub q)
  have hD : (J : Set (ι ⊕ Fin C.count)).PairwiseDisjoint (fun p => (F p).finsetCells) := by
    intro p hp q hq hne
    cases p with
    | inl p =>
      have hp' := Finset.inl_mem_disjSum.mp hp
      cases q with
      | inl q => exact hApart hp' (Finset.inl_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inl h))
      | inr q => exact hCross p hp' q
    | inr p =>
      cases q with
      | inl q => exact (hCross q (Finset.inl_mem_disjSum.mp hq) p).symm
      | inr q => exact C.disjoint (fun h => hne (congrArg Sum.inr h))
  have hAll : J.biUnion (fun p => (F p).finsetCells) =
      holes ∪ (Finset.univ : Finset (Fin C.count)).biUnion (fun p => (C.box p).finsetCells) := by
    ext u
    simp only [J, holes, Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, rfl⟩), h⟩
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, h⟩
    · rintro (⟨q, hq, hu⟩ | ⟨q, hu⟩)
      · exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩, hu⟩
      · exact ⟨Sum.inr q, Or.inr ⟨q, rfl⟩, hu⟩
  have hCover : J.biUnion (fun p => (F p).finsetCells) = B.finsetCells := by
    rw [hAll, C.cover, Finset.union_comm]
    exact Finset.sdiff_union_of_subset hHoleSub
  exact B.boundaryGaps_of_fat_partition J F gap hGap hW hN hD hCover (.inr p)
    (Finset.inr_mem_disjSum.mpr (Finset.mem_univ p)) j

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.boundaryGaps_of_fatComplement_p2mProof_f7f93dab7af0 := @ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.boundaryGaps_of_fatComplement_p2mProof_f7f93dab7af0
