-- Prove2me | Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
-- name    : RectangleTilingsProtectedFamilySelection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:10:34.2388+00:00
-- url     : https://prove2.me/theorems/b179b192-5dd3-5bd9-93c6-02ef7e59607f
-- title:
--   RectangleTilingsProtectedFamilySelection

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
import Definitions.hex_0e.hex_23.Def_RectangleTilingsPositiveOverlay
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Coherent selection of complete protected packet families

All packet boxes, private slots, kinds, internal guards and hole labels are
selected together. Matching actual finite charts transports the physical
endpoint tests and the complete owner vector, so validity congruence is proved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure RelativeProtectedPacketFamily (P : Finset (Box 4)) (movie : Fin 4)
    (window extent pitch clearance : ℕ) where
  packets : Finset (RelativeProtectedPacket P movie window extent pitch clearance)
  disjoint : (↑packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)).PairwiseDisjoint
    (fun T => T.positiveRegion.region)

namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}

def positiveRegion (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) :
    RelativePositiveRegion P window where
  region := T.packets.biUnion (fun U => U.positiveRegion.region)
  bound z hz := by
    obtain ⟨U, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact U.positiveRegion.bound z hz
  tiling := FiniteRegionTiling.biUnion T.packets _ T.disjoint (fun U _ => U.positiveRegion.tiling)

def carrierCount (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) : ℕ :=
  ∑ U ∈ T.packets, U.geometry.count

def centers (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) : Finset (Site 4) :=
  T.packets.image (fun U => U.center)





end RelativeProtectedPacketFamily



end ContinuousRectangleTilings


