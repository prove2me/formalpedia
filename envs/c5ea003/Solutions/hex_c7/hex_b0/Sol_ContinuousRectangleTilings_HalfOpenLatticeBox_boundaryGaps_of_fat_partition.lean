-- Prove2me | solution 1 for ContinuousRectangleTilings.HalfOpenLatticeBox.boundaryGaps_of_fat_partition
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:05:15.028028+00:00
-- url     : https://prove2.me/submissions/d64400e8-9391-4268-82b6-470c27e11bcd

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
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fat rectangular partitions give exact normal clearance at every port. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

/-- If a whole rectangular partition has positive minimum width, each
part meets an outside face or has at least that width of clearance. -/
theorem boundaryGaps_of_fat_partition_p2mProof_01c30012e8d4 {d : ℕ} {ι : Type*}
    (B : HalfOpenLatticeBox d) (I : Finset ι) (C : ι → HalfOpenLatticeBox d) (g : ℤ)
    (hg : 0 < g) (hWide : ∀ p ∈ I, ∀ j, g ≤ (C p).upper j - (C p).lower j)
    (hNest : ∀ p ∈ I, (C p).IsNestedIn B)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (C p).finsetCells)
    (hCover : I.biUnion (fun p => (C p).finsetCells) = B.finsetCells)
    (p : ι) (hp : p ∈ I) (axis : Fin d) :
    ((C p).lower axis = B.lower axis ∨ g ≤ (C p).lower axis - B.lower axis) ∧
      ((C p).upper axis = B.upper axis ∨ g ≤ B.upper axis - (C p).upper axis) := by
  have hP (j : Fin d) : (C p).lower j < (C p).upper j := by have h := hWide p hp j; omega
  have hAnchor : (C p).lower ∈ (C p).finsetCells :=
    ((C p).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hP j⟩)
  have hLast : Function.update (C p).lower axis ((C p).upper axis - 1) ∈ (C p).finsetCells := by
    apply ((C p).mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      rw [Function.update_self]
      have ht := hP axis
      omega
    · rw [Function.update_of_ne hj]
      exact ⟨le_rfl, hP j⟩
  constructor
  · by_cases h : (C p).lower axis = B.lower axis
    · exact Or.inl h
    · right
      let x := Function.update (C p).lower axis ((C p).lower axis - 1)
      have hx : x ∈ B.finsetCells := by
        apply (B.mem_finsetCells_iff _).mpr
        intro j
        have hN := hNest p hp j
        by_cases hj : j = axis
        · subst j
          dsimp only [x]
          rw [Function.update_self]
          have ht := hP axis
          omega
        · simpa [x, Function.update_of_ne hj] using And.intro hN.1 ((hP j).trans_le hN.2.2)
      rw [← hCover] at hx
      obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
      have hx' := ((C q).mem_finsetCells_iff _).mp hx
      have hqNe : p ≠ q := by
        intro he
        subst q
        have hh := (hx' axis).1
        simp [x] at hh
      have hEnd : (C q).upper axis ≤ (C p).lower axis := by
        by_contra! hEnd
        apply Finset.disjoint_left.mp (hApart hp hq hqNe) hAnchor
        apply ((C q).mem_finsetCells_iff _).mpr
        intro j
        have hX := hx' j
        by_cases hj : j = axis
        · subst j
          simp only [x, Function.update_self] at hX
          exact ⟨by omega, hEnd⟩
        · simpa only [x, Function.update_of_ne hj] using hX
      have hqW := hWide q hq axis
      have hqL := (hNest q hq axis).1
      omega
  · by_cases h : (C p).upper axis = B.upper axis
    · exact Or.inl h
    · right
      let x := Function.update (C p).lower axis ((C p).upper axis)
      have hx : x ∈ B.finsetCells := by
        apply (B.mem_finsetCells_iff _).mpr
        intro j
        have hN := hNest p hp j
        by_cases hj : j = axis
        · subst j
          dsimp only [x]
          rw [Function.update_self]
          exact ⟨hN.1.trans hN.2.1, lt_of_le_of_ne hN.2.2 h⟩
        · simpa [x, Function.update_of_ne hj] using And.intro hN.1 ((hP j).trans_le hN.2.2)
      rw [← hCover] at hx
      obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
      have hx' := ((C q).mem_finsetCells_iff _).mp hx
      have hqNe : p ≠ q := by
        intro he
        subst q
        have hh := (hx' axis).2
        simp [x] at hh
      have hBegin : (C p).upper axis ≤ (C q).lower axis := by
        by_contra! hBegin
        apply Finset.disjoint_left.mp (hApart hp hq hqNe) hLast
        apply ((C q).mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          rw [Function.update_self]
          have hX := (hx' axis).2
          simp only [x, Function.update_self] at hX
          omega
        · rw [Function.update_of_ne hj]
          simpa only [x, Function.update_of_ne hj] using hx' j
      have hqW := hWide q hq axis
      have hqU := (hNest q hq axis).2.2
      omega

end ContinuousRectangleTilings.HalfOpenLatticeBox

end

theorem solution : type_of% @ContinuousRectangleTilings.HalfOpenLatticeBox.boundaryGaps_of_fat_partition_p2mProof_01c30012e8d4 := @ContinuousRectangleTilings.HalfOpenLatticeBox.boundaryGaps_of_fat_partition_p2mProof_01c30012e8d4
