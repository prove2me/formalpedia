-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue.exists_birthPlacement
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:03:52.136921+00:00
-- url     : https://prove2.me/submissions/ff69791c-e7cc-46e8-9159-168227f5e831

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
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection

/-! The literal carrier keys determine the active projected array boxes,
regardless of which periodic representative supplies their heights. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {held : ArrayBoundary P movie scale}
  (H : CausalHoldingRoomCatalogue room mesh gap held)





include H in
theorem carrier_pairwise : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (gap : ℤ) := by
  intro p hp q hq hne
  have hp' : p ∈ held.carriers := hp
  have hq' : q ∈ held.carriers := hq
  rw [H.covers] at hp' hq'
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp'
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hq'
  by_cases he : z = u
  · subst u
    exact H.arrayApart z hz hu hne
  · obtain ⟨j, hs | hs⟩ := H.apart he
    · have h1 := (H.clear z p hz j).2
      have h2 := (H.clear u q hu j).1
      have hg := Int.natCast_nonneg gap
      exact ⟨j, Or.inl (by dsimp only [ArrayBoundary.atom, arrayFootprint] at h1 h2 ⊢; omega)⟩
    · have h1 := (H.clear z p hz j).1
      have h2 := (H.clear u q hu j).2
      have hg := Int.natCast_nonneg gap
      exact ⟨j, Or.inr (by dsimp only [ArrayBoundary.atom, arrayFootprint] at h1 h2 ⊢; omega)⟩



end ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

end

/-! Recover the exact endpoint tag from the slot that actually emitted each
array carrier, then read the reflected phase for the right-hand placement. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

open LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {born : ArrayBoundary P movie scale}

theorem exists_birthPlacement_p2mProof_cdacb4b3f1b2 (H : CausalHoldingRoomCatalogue room mesh gap born)
    (event : Fin events) (reverse : Bool) (birth : EventInterval) (cut : H.Slot → ℤ)
    (hTag : ∀ z, H.owner z = scheduledEventEndpointTag M event reverse birth.lower birth.width (cut z))
    (hHeight : ∀ z p, p ∈ (H.template z).carriers → born.height p = (cut z - birth.lower).toNat)
    {base : Finset (Site 3)} (hFit : born.Fits base birth.width) (hPeriod : (M : ℕ) ∣ birth.width) :
    let A := if reverse then born.waitingDual M else born
    ∃ X : EndpointArrayPlacement room reverse gap A, ∀ p ∈ A.carriers, (X.tag p).1 = some event := by
  intro A
  let original := if reverse then born.reflectHeight birth.width else born
  have hKeys : original.carriers = born.carriers := by cases reverse <;> rfl
  have hFoot (p : ArrayCarrier P) :
      arrayFootprint movie (original.atom p) scale = arrayFootprint movie (born.atom p) scale := by
    cases reverse <;> rfl
  have hSelection (p : ArrayCarrier P) (hp : p ∈ original.carriers) :
      ∃ z : H.Slot, p ∈ (H.template z).carriers := by
    rw [hKeys, H.covers] at hp
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp
    exact ⟨z, hz⟩
  let tag (p : ArrayCarrier P) :=
    if hp : p ∈ original.carriers then H.owner (hSelection p hp).choose
    else scheduledEventEndpointTag M event reverse birth.lower birth.width birth.lower
  have hOrigin (p : ArrayCarrier P) (hp : p ∈ original.carriers) : (tag p).1 = some event := by
    simp only [tag, dif_pos hp, hTag, scheduledEventEndpointTag]
  have hSide (p : ArrayCarrier P) (hp : p ∈ original.carriers) : (tag p).2.1 = reverse := by
    simp only [tag, dif_pos hp, hTag, scheduledEventEndpointTag]
  have hPhase (p : ArrayCarrier P) (hp : p ∈ original.carriers) : (tag p).2.2.val = original.height p % (M : ℕ) := by
    let z := (hSelection p hp).choose
    have hz : p ∈ (H.template z).carriers := (hSelection p hp).choose_spec
    have he : tag p = scheduledEventEndpointTag M event reverse birth.lower birth.width (cut z) := by
      simp only [tag, dif_pos hp, hTag, z]
    rw [he]
    change (if reverse then birth.width - (cut z - birth.lower).toNat else (cut z - birth.lower).toNat) %
      (M : ℕ) = original.height p % (M : ℕ)
    rw [← hHeight z p hz]
    cases reverse <;> rfl
  have hNest (p : ArrayCarrier P) (hp : p ∈ original.carriers) :
      (arrayFootprint movie (original.atom p) scale).IsNestedIn (room (tag p)) := by
    let z := (hSelection p hp).choose
    have hz : p ∈ (H.template z).carriers := (hSelection p hp).choose_spec
    have he : tag p = H.owner z := dif_pos hp
    rw [hFoot p, he]
    intro j
    have hc := H.clear z p hz j
    have hn := H.nested z j
    have hnn := Int.natCast_nonneg gap
    change (H.room z).lower j + (gap : ℤ) ≤ (arrayFootprint movie (born.atom p) scale).lower j ∧
      (arrayFootprint movie (born.atom p) scale).upper j + (gap : ℤ) ≤ (H.room z).upper j at hc
    exact ⟨by have hL := hc.1; have hR := hn.1; omega, arrayFootprint_ordered movie (born.atom p) scale j,
      by have hL := hc.2; have hR := hn.2.2; omega⟩
  let X : EndpointArrayPlacement room reverse gap original :=
    ⟨tag, hSide, hPhase, hNest, fun p hp q hq hne _ => by
      rw [hFoot p, hFoot q]
      exact H.carrier_pairwise (hKeys ▸ hp) (hKeys ▸ hq) hne⟩
  have hDual : original.PhaseMatched M A := by
    cases reverse
    · exact ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
    · exact ArrayBoundary.PhaseMatched.reflect_periodic_to_waitingDual M
        (show born.PhaseMatched M born from ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩) hFit hPeriod
  exact ⟨X.transfer hDual, fun p hp => hOrigin p (hDual.1.symm ▸ hp)⟩

end ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue.exists_birthPlacement_p2mProof_cdacb4b3f1b2 := @ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue.exists_birthPlacement_p2mProof_cdacb4b3f1b2
