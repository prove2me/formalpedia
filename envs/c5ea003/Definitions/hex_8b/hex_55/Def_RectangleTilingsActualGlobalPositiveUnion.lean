-- Prove2me | Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
-- name    : RectangleTilingsActualGlobalPositiveUnion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:54:45.300741+00:00
-- url     : https://prove2.me/theorems/8b559cad-7ebf-5ee9-829e-4d86852b45cd
-- title:
--   RectangleTilingsActualGlobalPositiveUnion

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
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition

/-!
# Actual global positive palette unions

Physical packet data carry literal endpoint witnesses and an actual support
bound. Regulated level separation and local private indices then derive
global disjointness and the exact entire owner vector of every finite union.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

structure ActualProtectedPositivePacket {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (A R extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ) (kind : CoreRodPaletteKind) where
  center : Site 4
  packet : ProtectedPositivePacket P center (extent : ℤ) (pitch : ℤ) (clearance : ℤ) slot kind
  levels : ∀ i, center i ∈ actualEndpointLevels F x A anchor i
  near : ∀ k z, z ∈ (packet.box k).cells → CoordinateDistLE (R * F.scale) z anchor

def ActualProtectedPositivePacket.region {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {A R extent pitch clearance : ℕ} {anchor : Site 4} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind) : Finset (Site 4) :=
  T.packet.region





theorem actualEndpointLevels_recenter {d nearFactor gap A H : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (p q : Site d)
    (hpq : CoordinateDistLE (H * F.scale) p q) (i : Fin d) :
    actualEndpointLevels F x A p i ⊆ actualEndpointLevels F x (A + H) q i := by
  intro a ha
  obtain ⟨B, hB, he⟩ := (mem_actualEndpointLevels F x A p i a).mp ha
  obtain ⟨w, hw, hwp⟩ := nearbyAssignedBoxes_site_witness F x A p hB
  have hwq : CoordinateDistLE ((A + H) * F.scale) w q :=
    (hwp.triangle hpq).mono (by nlinarith)
  exact (mem_actualEndpointLevels F x (A + H) q i a).mpr
    ⟨B, hw ▸ nearbyAssignedBoxes_mem F x (A + H) q w hwq, he⟩

def ActualProtectedPositivePacket.reanchor {nearFactor gap A R H extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance p slot kind)
    (q : Site 4) (hpq : CoordinateDistLE (H * F.scale) p q) :
    ActualProtectedPositivePacket F x P (A + H) (R + H) extent pitch clearance q slot kind where
  center := T.center
  packet := T.packet
  levels i := actualEndpointLevels_recenter F x p q hpq i (T.levels i)
  near k z hz := ((T.near k z hz).triangle hpq).mono (by nlinarith)





end ContinuousRectangleTilings


