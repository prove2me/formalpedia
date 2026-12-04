-- Prove2me | Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
-- name    : RectangleTilingsScheduledEventEndpointRooms
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:09:08.065477+00:00
-- url     : https://prove2.me/theorems/4b29a331-5628-5153-a241-780bf3eac7e1
-- title:
--   RectangleTilingsScheduledEventEndpointRooms

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_bf.hex_d5.Def_RectangleTilingsScheduledOrdinaryCompartments
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Use the actual shared residue rooms at both ends of the outside movie. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

/-- The exact endpoint tag follows the local event time. At the inward
end it uses the reflected height of the very same physical carrier. -/
def scheduledEventEndpointTag (M : ℕ+) {events : ℕ} (event : Fin events)
    (reverse : Bool) (start : ℤ) (height : ℕ) (cut : ℤ) : MovieEndpointTag M events :=
  let front := (cut - start).toNat
  let literal := if reverse then height - front else front
  (some event, reverse, ⟨literal % (M : ℕ), Nat.mod_lt _ M.pos⟩)

/-- The one preselected machine compartment for each actual local cut
automatically satisfies the room allocator's size test. Cuts at the
same residue can share a compartment. Its allocated cells stay distinct. -/
theorem scheduledEventEndpointCompartment_budgets {ι σ κ : Type} [Fintype σ]
    (M : ℕ+) {events : ℕ} (event : Fin events) (reverse : Bool)
    (B : HalfOpenLatticeBox 3) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3)
    (side width depth margin outerMargin guard : ℕ)
    (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ) (height : ℕ)
    (mesh fat roomMargin maxPorts stationaryBound rawWidth stationaryWidth : ℕ)
    (hS : S.card ≤ maxPorts) (hStation : Fintype.card σ ≤ stationaryBound) :
    let pitch := gridPitch mesh
    let size := max rawWidth stationaryWidth
    let wide := 2 * (roomMargin : ℤ) +
      (((2 * maxPorts : ℕ) : ℤ) + (((maxPorts + stationaryBound) * size + 2 * maxPorts : ℕ) : ℤ) + 3) * pitch
    let compartment (z : Cut S level len start finish) := G.room (scheduledEventEndpointTag M event reverse start height z.val)
    (fat : ℤ) + pitch ≤ (outerMargin : ℤ) → wide ≤ (side : ℤ) →
    (∀ z j, B.lower j + ((fat : ℤ) + pitch) ≤ (compartment z).lower j ∧
      (compartment z).upper j + ((fat : ℤ) + pitch) ≤ B.upper j) ∧
    (∀ z j, 2 * (roomMargin : ℤ) + ((Fintype.card (Cut S level len start finish) : ℤ) +
      ((Fintype.card ↥S + Fintype.card σ) * size + Fintype.card (Slot S level len start finish) : ℕ) + 3) * pitch ≤
      (compartment z).upper j - (compartment z).lower j) := by
  intro pitch size wide compartment hInset hWidth
  have hz : 0 ≤ pitch := by simp [pitch, gridPitch]
  obtain ⟨hCuts, hSlots⟩ := scheduled_ordinary_compartment_budgets (σ := σ) S level len start finish
    maxPorts stationaryBound rawWidth stationaryWidth hS hStation
  refine ⟨?_, ?_⟩
  · intro z j
    have hRoom := G.roomNested (scheduledEventEndpointTag M event reverse start height z.val) j
    have hWall := G.wall j
    change _ ≤ (compartment z).lower j ∧ _ ∧ (compartment z).upper j ≤ _ at hRoom
    exact ⟨by have h := hRoom.1; omega, by have h := hRoom.2.2; omega⟩
  · intro z j
    have hc := Int.ofNat_le.mpr hCuts
    have hs := Int.ofNat_le.mpr hSlots
    have hr := G.roomWidth (scheduledEventEndpointTag M event reverse start height z.val) j
    change (compartment z).upper j - (compartment z).lower j = _ at hr
    rw [hr]
    refine le_trans ?_ hWidth
    apply add_le_add_right (mul_le_mul_of_nonneg_right _ hz)
    dsimp only [size]
    omega



end ContinuousRectangleTilings.LiteralCohortTags


