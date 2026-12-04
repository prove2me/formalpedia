-- Prove2me | Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
-- name    : RectangleTilingsCausalOrdinaryArrayState
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:52:55.82796+00:00
-- url     : https://prove2.me/theorems/eddc41c8-adcf-5723-8d6a-cfbbc0b2c262
-- title:
--   RectangleTilingsCausalOrdinaryArrayState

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_cc.hex_bc.Def_RectangleTilingsCausalEndpointArrayPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Keep the actual ordinary room atlas and the cap's fixed initial stock
through each chronological cell. The right state reads its machine phase
from the periodic dual of the inward arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure CausalOrdinaryArrayState {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
    (room : MovieEndpointTag M events → HalfOpenLatticeBox 3) (reverse : Bool)
    (mesh gap slotsPerBirth arraysPerSlot : ℕ) (cap : ArrayBoundary P movie scale) (k : ℕ)
    (held : ArrayBoundary P movie scale) where
  ordinary : ArrayBoundary P movie scale
  catalogue : CausalHoldingRoomCatalogue room mesh gap ordinary
  split : held.carriers = cap.carriers ∪ ordinary.carriers
  ordinaryOrigin : ∀ z : catalogue.Slot, ∃ e : Fin events, (catalogue.owner z).1 = some e ∧ e.val < k
  slots : Fintype.card catalogue.Slot ≤ k * slotsPerBirth
  arrays : ∀ z : catalogue.Slot, (catalogue.template z).carriers.card ≤ arraysPerSlot
  placement : EndpointArrayPlacement.BeforeCell room reverse gap k
    (if reverse then held.waitingDual M else held)

namespace CausalOrdinaryArrayState

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held born next : ArrayBoundary P movie scale} {k : ℕ}

def start (hPlace : EndpointArrayPlacement.BeforeCell room reverse gap 0
      (if reverse then cap.waitingDual M else cap)) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap 0 cap where
  ordinary := ArrayBoundary.empty P movie scale
  catalogue := CausalHoldingRoomCatalogue.empty
  split := by simp [ArrayBoundary.empty]
  ordinaryOrigin z := Empty.elim z
  slots := by simp [CausalHoldingRoomCatalogue.empty]
  arrays z := Empty.elim z
  placement := hPlace

def wait (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap (k + 1) held where
  ordinary := X.ordinary
  catalogue := X.catalogue
  split := X.split
  ordinaryOrigin := fun z => by
    obtain ⟨e, he, h⟩ := X.ordinaryOrigin z
    exact ⟨e, he, h.trans_le (Nat.le_succ _)⟩
  slots := X.slots.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  arrays := X.arrays
  placement := EndpointArrayPlacement.beforeCell_wait X.placement





def afterBirth (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held)
    (event : Fin events) (hIndex : event.val = k)
    (R : CausalHoldingRoomCatalogue room mesh gap born)
    (hOrigin : ∀ z : R.Slot, (R.owner z).1 = some event)
    (hSlots : Fintype.card R.Slot ≤ slotsPerBirth) (hArrays : ∀ z, (R.template z).carriers.card ≤ arraysPerSlot)
    (hRoom : Pairwise fun a b => (room a).SeparatedBy (room b) 1)
    (hPlace : ∃ Y : EndpointArrayPlacement room reverse gap (if reverse then born.waitingDual M else born),
      ∀ p ∈ born.carriers, (Y.tag p).1 = some event)
    (hDis : Disjoint held.carriers born.carriers) (hKeys : next.carriers = held.carriers ∪ born.carriers)
    (hOld : ∀ p ∈ held.carriers, Nat.ModEq M (next.height p) (held.height p))
    (hNew : ∀ p ∈ born.carriers, next.height p = born.height p) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap (k + 1) next := by
  have hSub : X.ordinary.carriers ∪ born.carriers ⊆ next.carriers := by
    rw [hKeys, X.split]
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  let combined : ArrayBoundary P movie scale :=
    ⟨X.ordinary.carriers ∪ born.carriers, next.height, fun p hp q hq h => next.disjoint (hSub hp) (hSub hq) h⟩
  have hFresh (z : X.catalogue.Slot) (u : R.Slot) : X.catalogue.owner z ≠ R.owner u := by
    intro he
    obtain ⟨e, he', hEarly⟩ := X.ordinaryOrigin z
    have h := Option.some.inj (he'.symm.trans ((congrArg Prod.fst he).trans (hOrigin u)))
    exact (ne_of_lt hEarly) ((congrArg Fin.val h).trans hIndex)
  let H := X.catalogue.append (next := combined) R (X.catalogue.rooms_apart_of_distinct_compartments R hRoom hFresh) rfl
  refine ⟨combined, H, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKeys, X.split]
    change (_ ∪ _) ∪ _ = _ ∪ (_ ∪ _)
    ac_rfl
  · rintro (z | u)
    · obtain ⟨e, he, hEarly⟩ := X.ordinaryOrigin z
      exact ⟨e, he, hEarly.trans_le (Nat.le_succ _)⟩
    · exact ⟨event, hOrigin u, hIndex ▸ Nat.lt_succ_self event.val⟩
  · change Fintype.card (X.catalogue.Slot ⊕ R.Slot) ≤ _
    rw [Fintype.card_sum, Nat.succ_mul]
    exact Nat.add_le_add X.slots hSlots
  · rintro (z | u)
    · exact X.arrays z
    · exact hArrays u
  · have hPrior := X.placement
    cases reverse
    · obtain ⟨Y, hY⟩ := hPlace
      exact hIndex ▸ EndpointArrayPlacement.beforeCell_after_birth event (hIndex.symm ▸ hPrior)
        Y hY hDis hKeys hOld hNew
    · obtain ⟨Y, hY⟩ := hPlace
      exact hIndex ▸ EndpointArrayPlacement.beforeCell_after_reflected_birth event
        (hIndex.symm ▸ hPrior) Y hY hDis hKeys hOld hNew

end CausalOrdinaryArrayState
end ContinuousRectangleTilings.ProjectedArray


