-- Prove2me | Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
-- name    : RectangleTilingsCausalHoldingRoomCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:43:49.448799+00:00
-- url     : https://prove2.me/theorems/fb1fa374-d1f7-52a5-af4b-02c518f649bf
-- title:
--   RectangleTilingsCausalHoldingRoomCatalogue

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_cc.hex_bc.Def_RectangleTilingsCausalEndpointArrayPlacement
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry

/-! The next ordinary event sees the same local holding rooms originally
used by its predecessors, even when their array heights have changed. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure CausalHoldingRoomCatalogue {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {events : ℕ} (compartment : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (mesh gap : ℕ) (held : ArrayBoundary P movie scale) where
  Slot : Type
  finiteSlots : Fintype Slot
  room : Slot → HalfOpenLatticeBox 3
  template : Slot → ArrayBoundary P movie scale
  owner : Slot → MovieEndpointTag M events
  covers : held.carriers = (@Finset.univ Slot finiteSlots).biUnion (fun z => (template z).carriers)
  nested : ∀ z, (room z).IsNestedIn (compartment (owner z))
  width : ∀ z j, (room z).upper j - (room z).lower j = (mesh : ℤ)
  grid : ∀ z j, (mesh : ℤ) ∣ (room z).lower j ∧ (mesh : ℤ) ∣ (room z).upper j
  apart : Pairwise fun z u => (room z).SeparatedBy (room u) 1
  clear : ∀ z p, p ∈ (template z).carriers → ∀ j,
    (room z).lower j + (gap : ℤ) ≤ (arrayFootprint movie ((template z).atom p) scale).lower j ∧
    (arrayFootprint movie ((template z).atom p) scale).upper j + (gap : ℤ) ≤ (room z).upper j
  arrayApart : ∀ z, ((template z).carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie ((template z).atom p) scale).SeparatedBy
      (arrayFootprint movie ((template z).atom q) scale) (gap : ℤ)

namespace CausalHoldingRoomCatalogue

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {B : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {stored born next : ArrayBoundary P movie scale}

instance (H : CausalHoldingRoomCatalogue B mesh gap stored) : Fintype H.Slot := H.finiteSlots

def empty : CausalHoldingRoomCatalogue B mesh gap (ArrayBoundary.empty P movie scale) where
  Slot := Empty
  finiteSlots := inferInstance
  room := Empty.elim
  template := Empty.elim
  owner := Empty.elim
  covers := by simp [ArrayBoundary.empty]
  nested z := Empty.elim z
  width z := Empty.elim z
  grid z := Empty.elim z
  apart z := Empty.elim z
  clear z := Empty.elim z
  arrayApart z := Empty.elim z



def append (L : CausalHoldingRoomCatalogue B mesh gap stored) (R : CausalHoldingRoomCatalogue B mesh gap born)
    (hCross : ∀ z u, (L.room z).SeparatedBy (R.room u) 1)
    (hNext : next.carriers = stored.carriers ∪ born.carriers) : CausalHoldingRoomCatalogue B mesh gap next where
  Slot := L.Slot ⊕ R.Slot
  finiteSlots := inferInstance
  room := Sum.elim L.room R.room
  template := Sum.elim L.template R.template
  owner := Sum.elim L.owner R.owner
  covers := by
    rw [hNext, L.covers, R.covers]
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h => h.elim (fun ⟨z, hz⟩ => ⟨.inl z, hz⟩) (fun ⟨z, hz⟩ => ⟨.inr z, hz⟩),
      fun ⟨z, hz⟩ => z.casesOn (fun t ht => Or.inl ⟨t, ht⟩) (fun t ht => Or.inr ⟨t, ht⟩) hz⟩
  nested := fun | .inl z => L.nested z | .inr z => R.nested z
  width := fun | .inl z => L.width z | .inr z => R.width z
  grid := fun | .inl z => L.grid z | .inr z => R.grid z
  apart := by
    rintro (z | z) (u | u) hn
    · exact L.apart (fun h => hn (congrArg Sum.inl h))
    · exact hCross z u
    · exact (hCross u z).symm
    · exact R.apart (fun h => hn (congrArg Sum.inr h))
  clear := fun | .inl z => L.clear z | .inr z => R.clear z
  arrayApart := fun | .inl z => L.arrayApart z | .inr z => R.arrayApart z

theorem rooms_apart_of_distinct_compartments
    (L : CausalHoldingRoomCatalogue B mesh gap stored) (R : CausalHoldingRoomCatalogue B mesh gap born)
    (hCompartment : Pairwise fun a b => (B a).SeparatedBy (B b) 1)
    (hFresh : ∀ z u, L.owner z ≠ R.owner u) (z : L.Slot) (u : R.Slot) :
    (L.room z).SeparatedBy (R.room u) 1 := by
  have hx := (hCompartment (hFresh z u)).mono_endpoints
    (fun j => ⟨(L.nested z j).1, (L.nested z j).2.2⟩)
  exact (hx.symm.mono_endpoints (fun j => ⟨(R.nested u j).1, (R.nested u j).2.2⟩)).symm





end CausalHoldingRoomCatalogue
end ContinuousRectangleTilings.ProjectedArray


