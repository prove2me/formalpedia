-- Prove2me | Definitions.hex_2d.hex_8d.Def_RectangleTilingsActualProtectedFamilyNormalization
-- name    : RectangleTilingsActualProtectedFamilyNormalization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:13:48.357735+00:00
-- url     : https://prove2.me/theorems/2d8d9872-f5c4-5236-8d29-8f007da315fe
-- title:
--   RectangleTilingsActualProtectedFamilyNormalization

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Normalize genuinely constructed actual positive packet families

The complete physical family is normalized at once. Its actual endpoint
witnesses, full charge vector, carrier count and literal directional
owner fragments become certificates for finite-chart selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap A R extent pitch clearance margin : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {ι : Type*} [Fintype ι] {slot : ι → ℕ} {kind : ι → CoreRodPaletteKind}
    (packet : ∀ r, ActualProtectedPositivePacket F x P A R extent pitch clearance p (slot r) (kind r))
    (movie : Fin 4) (holeKind : ∀ r, Fin (packet r).packet.count → DirectionalHoleKind movie)
    (hinternal : ∀ r, Pairwise fun k l => ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (margin : ℤ))

def normalizedActualPacket (r : ι) :
    RelativeProtectedPacket P movie (R * F.scale) extent pitch clearance :=
  (packet r).normalizeProtected movie (holeKind r) margin (hinternal r)

omit [Fintype ι] in
theorem normalizedActualPacket_region (r : ι) :
    (normalizedActualPacket packet movie holeKind hinternal r).positiveRegion.region =
      (packet r).region.image (fun z => -p + z) := by
  change ((packet r).packet.translate (-p)).region = _
  exact (packet r).packet.translate_region (-p)

def normalizeActualProtectedFamily
    (hdisjoint : Pairwise fun r s => Disjoint (packet r).region (packet s).region) :
    RelativeProtectedPacketFamily P movie (R * F.scale) extent pitch clearance where
  packets := Finset.univ.image (normalizedActualPacket packet movie holeKind hinternal)
  disjoint := by
    intro U hU V hV hne
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    have hrs : r ≠ s := fun he => hne (congrArg (normalizedActualPacket packet movie holeKind hinternal) he)
    change Disjoint (normalizedActualPacket packet movie holeKind hinternal r).positiveRegion.region
      (normalizedActualPacket packet movie holeKind hinternal s).positiveRegion.region
    rw [normalizedActualPacket_region, normalizedActualPacket_region]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hz'
    have huv : u = v := add_left_cancel (heu.trans hev.symm)
    exact Finset.disjoint_left.mp (hdisjoint hrs) hu (huv.symm ▸ hv)

variable (hdisjoint : Pairwise fun r s => Disjoint (packet r).region (packet s).region)











end

end ContinuousRectangleTilings


