-- Prove2me | solution 1 for ContinuousRectangleTilings.actualNativeExterior_removeContinuingRods
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:07:57.009941+00:00
-- url     : https://prove2.me/submissions/fbb57c99-3b2d-4a19-a74f-3314a8bf3793

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Removing the exact continuing rods from an already connected native
exterior preserves its connectivity. Adjacent native primitives may
occur, and all detours stay clear of the actual native union. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem actualNativeExterior_removeContinuingRods_p2mProof_44c87a87f5c2 {ι κ : Type}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (R : κ → HalfOpenLatticeBox 3) :
    let native := I.biUnion fun p => (W p).finsetCells
    let foreign := J.biUnion fun p => (R p).finsetCells
    RegionPathConnected LatticeUnitAdjacent (B.cells \ (native : Set (Site 3))) →
    (B.finsetCells \ native).Nonempty →
    (∀ r ∈ J, (R r).IsNestedIn B) →
    (∀ r ∈ J, ∀ j, (R r).lower j < (R r).upper j) →
    (∀ r ∈ J, NonspanningTwo B (R r)) →
    ((J : Set κ).Pairwise fun r s => (R r).SeparatedBy (R s) 1) →
    (∀ r ∈ J, ∀ w ∈ I, (R r).SeparatedBy (W w) 1) →
    RegionPathConnected LatticeUnitAdjacent (B.cells \ ((native ∪ foreign : Finset (Site 3)) : Set (Site 3))) ∧
      (B.finsetCells \ (native ∪ foreign)).Nonempty := by
  intro native foreign hConnected hNonempty hNest hPos hSpan hPair hClear
  let Ω := B.cells \ (native : Set (Site 3))
  let collar (r : κ) := (collarOuter B (R r)).cells \ (R r).cells
  let punctures : Set (Site 3) := {u | ∃ r ∈ J, u ∈ (R r).cells}
  have hPath (r : κ) (hr : r ∈ J) : RegionPathConnected LatticeUnitAdjacent (collar r) := by
    intro u v hu hv
    apply Relation.ReflTransGen.mono ?_ (collar_connected B (R r) (hNest r hr) (hPos r hr) (hSpan r hr) hu hv)
    rintro x z ⟨hx, hz, j, hs, he⟩
    exact ⟨hx, hz, j, hs.imp Eq.symm Eq.symm, he⟩
  have hCollar (r : κ) (hr : r ∈ J) : (collar r).Nonempty :=
    collar_nonempty B (R r) (hNest r hr) (hPos r hr) (hSpan r hr)
  have hCover : punctures = (foreign : Set (Site 3)) := by
    ext u
    simp only [punctures, Set.mem_setOf_eq, Finset.mem_coe, foreign, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff]
  have hKeep (r : κ) (hr : r ∈ J) : collar r ⊆ Ω \ punctures := by
    intro u hu
    have hBounding := (nested_collar B (R r) (hNest r hr)).2
    refine ⟨⟨fun j => ⟨(hBounding j).1.trans (hu.1 j).1, (hu.1 j).2.trans_le (hBounding j).2.2⟩, ?_⟩, ?_⟩
    · intro hw
      obtain ⟨w, hw, huW⟩ := Finset.mem_biUnion.mp hw
      exact Set.disjoint_left.mp (clipped_collar_avoids_box B (R r) (W w)
        (hClear r hr w hw)) hu.1 ((W w).mem_finsetCells_iff u |>.mp huW)
    · rintro ⟨s, hs, huS⟩
      by_cases h : r = s
      · subst s
        exact hu.2 huS
      · exact Set.disjoint_left.mp (clipped_collar_avoids_box B (R r) (R s)
          (hPair hr hs h)) hu.1 huS
  have hFront (r : κ) (_ : r ∈ J) {u v : Site 3}
      (hu : u ∈ Ω \ (R r).cells) (_ : v ∈ Ω)
      (hv : v ∈ (R r).cells) (hUV : LatticeUnitAdjacent u v) : u ∈ collar r := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have hj := hv j
    have hStep : (R r).lower j - 1 ≤ u j ∧ u j < (R r).upper j + 1 := by
      by_cases hi : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j hi]
        omega
    exact ⟨max_le (hu.1.1 j).1 hStep.1, lt_min (hu.1.1 j).2 hStep.2⟩
  have hOuter := regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    J (fun r => (R r).cells) collar hConnected hPath hCollar hKeep hFront
  have hRead : Ω \ punctures = B.cells \ ((native ∪ foreign : Finset (Site 3)) : Set (Site 3)) := by
    rw [hCover]
    ext u
    simp only [Ω, Set.mem_diff, Finset.mem_coe, Finset.mem_union]
    tauto
  refine ⟨hRead ▸ hOuter, ?_⟩
  by_cases h : J.Nonempty
  · obtain ⟨r, hr⟩ := h
    obtain ⟨u, hu⟩ := hCollar r hr
    have hU : u ∈ B.cells \ ((native ∪ foreign : Finset (Site 3)) : Set (Site 3)) := hRead ▸ hKeep r hr hu
    exact ⟨u, Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff u).mpr hU.1, hU.2⟩⟩
  · have hJ := Finset.not_nonempty_iff_eq_empty.mp h
    have hy : foreign = ∅ := by simp [foreign, hJ]
    simpa only [hy, Finset.union_empty] using hNonempty

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.actualNativeExterior_removeContinuingRods_p2mProof_44c87a87f5c2 := @ContinuousRectangleTilings.actualNativeExterior_removeContinuingRods_p2mProof_44c87a87f5c2
