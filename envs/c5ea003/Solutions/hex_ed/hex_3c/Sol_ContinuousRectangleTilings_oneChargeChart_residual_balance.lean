-- Prove2me | solution 1 for ContinuousRectangleTilings.oneChargeChart_residual_balance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:14:54.622241+00:00
-- url     : https://prove2.me/submissions/8207692e-be6b-4502-ac76-6f9e9086f3ec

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read a single physical move into the fixed-size charge catalogue.
A normal block either sees both original terminal cross-sections or
sees neither. The two visible charges cancel before any grid is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PeriodicMovieClip



end PeriodicMovieClip

/-- The actual old boxes have the opposite effect on their owners'
residual charges. If the endpoints occupy one common cell, both
summands of the balance occur in that cell. -/
theorem oneChargeChart_residual_balance_p2mProof_d91d618090af {Q : Finset (Box 3)} {V : Type}
    (cell : V → HalfOpenLatticeBox 3) (start finish : V)
    (input output : HalfOpenLatticeBox 3) (active : Prop) (old : V → Finset Bool)
    (hMembers : ∀ v b, b ∈ old v ↔ active ∧ v = (if b then finish else start)) :
    let q := if active then finiteRegionCharge Q input.finsetCells else 0
    let H := fun b : Bool => if b then output else input
    (∀ v, finiteRegionCharge Q (cell v).finsetCells = 0) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    Disjoint input.finsetCells output.finsetCells →
    (active → input.finsetCells ⊆ (cell start).finsetCells ∧ output.finsetCells ⊆ (cell finish).finsetCells) →
    ∀ v, finiteRegionCharge Q ((cell v).finsetCells \ (old v).biUnion (fun b => (H b).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0) := by
  intro q H hCell hCancel hDis hFit v
  let inV := if active ∧ v = start then input.finsetCells else ∅
  let outV := if active ∧ v = finish then output.finsetCells else ∅
  have hOld : (old v).biUnion (fun b => (H b).finsetCells) = inV ∪ outV := by
    ext u
    simp only [Finset.mem_biUnion, hMembers, Finset.mem_union, H]
    constructor
    · rintro ⟨b, hb, hu⟩
      cases b
      · have h : active ∧ v = start := hb
        exact Or.inl (by simpa only [inV, if_pos h] using hu)
      · have h : active ∧ v = finish := hb
        exact Or.inr (by simpa only [outV, if_pos h] using hu)
    · rintro (hu | hu)
      · by_cases h : active ∧ v = start
        · exact ⟨false, h, by simpa only [inV, if_pos h] using hu⟩
        · simp only [inV, if_neg h, Finset.notMem_empty] at hu
      · by_cases h : active ∧ v = finish
        · exact ⟨true, h, by simpa only [outV, if_pos h] using hu⟩
        · simp only [outV, if_neg h, Finset.notMem_empty] at hu
  have hInV : inV ⊆ (cell v).finsetCells := by
    by_cases h : active ∧ v = start
    · rw [show inV = input.finsetCells from if_pos h, h.2]
      exact (hFit h.1).1
    · rw [show inV = ∅ from if_neg h]
      exact Finset.empty_subset _
  have hOutV : outV ⊆ (cell v).finsetCells := by
    by_cases h : active ∧ v = finish
    · rw [show outV = output.finsetCells from if_pos h, h.2]
      exact (hFit h.1).2
    · rw [show outV = ∅ from if_neg h]
      exact Finset.empty_subset _
  have hInDis : inV ⊆ input.finsetCells := by
    by_cases h : active ∧ v = start <;> simp [inV, h]
  have hOutDis : outV ⊆ output.finsetCells := by
    by_cases h : active ∧ v = finish <;> simp [outV, h]
  rw [hOld, finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.union_subset hInV hOutV),
    finiteRegionCharge_union _ _ _ (hDis.mono hInDis hOutDis), hCell v]
  have hEmpty : finiteRegionCharge Q (∅ : Finset (Site 3)) = 0 := by simp [finiteRegionCharge]
  have hInQ : finiteRegionCharge Q inV =
      (if active ∧ v = start then finiteRegionCharge Q input.finsetCells else 0) := by
    by_cases h : active ∧ v = start
    · rw [if_pos h, show inV = input.finsetCells from if_pos h]
    · rw [if_neg h, show inV = ∅ from if_neg h, hEmpty]
  have hOutQ : finiteRegionCharge Q outV =
      (if active ∧ v = finish then finiteRegionCharge Q output.finsetCells else 0) := by
    by_cases h : active ∧ v = finish
    · rw [if_pos h, show outV = output.finsetCells from if_pos h]
    · rw [if_neg h, show outV = ∅ from if_neg h, hEmpty]
  rw [hInQ, hOutQ]
  by_cases ha : active
  · have he : finiteRegionCharge Q output.finsetCells = -finiteRegionCharge Q input.finsetCells := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hCancel ha
    dsimp only [q]
    rw [if_pos ha, he]
    have ht (w : V) : (active ∧ v = w) ↔ v = w := ⟨And.right, fun h => ⟨ha, h⟩⟩
    simp only [ht]
    by_cases hs : v = start <;> by_cases hf : v = finish
    · simp only [if_pos hs, if_pos hf, add_neg_cancel, sub_self]
    · simp only [if_pos hs, if_neg hf, add_zero]
    · simp only [if_neg hs, if_pos hf, zero_add, zero_sub, neg_neg, sub_zero]
    · simp only [if_neg hs, if_neg hf, add_zero, sub_zero]
  · simp only [q, ha, false_and, if_false, add_zero, sub_self]
    split <;> split <;> rfl

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.oneChargeChart_residual_balance_p2mProof_d91d618090af := @ContinuousRectangleTilings.oneChargeChart_residual_balance_p2mProof_d91d618090af
