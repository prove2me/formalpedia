-- Prove2me | Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
-- name    : RectangleTilingsActualCompactPositiveFamilies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:02:59.349495+00:00
-- url     : https://prove2.me/theorems/8fe69b4c-5786-5547-930e-9b075dec6164
-- title:
--   RectangleTilingsActualCompactPositiveFamilies

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Selected actual positive compact correction families

Each component's real correction route is selected once. All its active
requests then use the prescribed private indices. The resulting actual
positive packets retain bounded request labels and literal endpoint runs,
and together with the relocated core preserve the complete original vector.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def ActualProtectedPositivePacket.empty {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (A R extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ) (kind : CoreRodPaletteKind) :
    ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind where
  center := (F.boxAt x anchor).lower
  packet := {
    count := 0
    box := Fin.elim0
    internal_disjoint := fun k => Fin.elim0 k
    palette := fun k => Fin.elim0 k
    tiling := by simpa using FiniteRegionTiling.empty P }
  levels i := (mem_actualEndpointLevels F x A anchor i _).mpr
    ⟨F.boxAt x anchor, nearbyAssignedBoxes_mem F x A anchor anchor (CoordinateDistLE.refl _ _), Or.inl rfl⟩
  near k := Fin.elim0 k

@[simp] theorem ActualProtectedPositivePacket.empty_region {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (A R extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ) (kind : CoreRodPaletteKind) :
    (ActualProtectedPositivePacket.empty F x P A R extent pitch clearance anchor slot kind).region = ∅ := by
  simp [ActualProtectedPositivePacket.empty, ActualProtectedPositivePacket.region, ProtectedPositivePacket.region]

def ActualCompactCorrectionActive {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) : Prop :=
  if h : 0 < (C.placement.move r.1).distance then (route r.1 h).weight r.2.2.1 r.2.2.2 ≠ 0 else False

def actualCompactCorrectionRequestVector {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  if h : 0 < (C.placement.move r.1).distance then
    faceOwnerCharge r.2.2.2.val r.2.2.1.val H
      (projectedRunChargeMap P (C.placement.move r.1).axis M (fun R hR => hM R hR (C.placement.move r.1).axis)
        (((C.placement.move r.1).endpointRun r.2.1).lower (C.placement.move r.1).axis)
        (C.placement.move r.1).distance (C.placement.move_distance_dvd r.1)
        (signedRunTransfer (relocationEndpointSign (C.placement.move r.1).forward r.2.1)
          ((route r.1 h).weight r.2.2.1 r.2.2.2))) else 0

structure BoundedActualRunPacketChoice {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (minimum extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ)
    (run : Fin 4) (start finish : ℤ) (source target : HalfOpenLatticeBox 4) (active : Prop)
    (vector : HalfOpenLatticeBox 4 → RectangleChargeRing P) (K : ℕ) where
  face : Fin 4
  face_ne : face ≠ run
  packet : ActualProtectedPositivePacket F x P 3 6 extent pitch clearance anchor slot (.rod face run)
  count_le : packet.packet.count ≤ K
  literal : ∀ k, (packet.packet.box k).lower run = start ∧ (packet.packet.box k).upper run = finish
  transverse_width : ∀ k j, j ≠ run → (minimum : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
    (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * (extent : ℤ)
  face_depths : ∀ k, (minimum : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
    (minimum : ℤ) ≤ (packet.packet.box k).upper face - packet.center face
  fits : ∀ k, FitsOrientedSharedFace source target face (packet.center face) (packet.packet.box k) ∨
    FitsOrientedSharedFace target source face (packet.center face) (packet.packet.box k)
  internal_margin : ℕ
  internal_separated : Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (internal_margin : ℤ)
  inactive_empty : ¬ active → packet.region = ∅
  charge : ∀ H, actualCarrierVector F x P packet.region H = vector H

abbrev ActualCompactCorrectionChoice {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (a K : ℕ) (r : ActualCompactCorrectionRequest C) (slot : ℕ) :=
  BoundedActualRunPacketChoice F x P a (a * M) pitch clearance B.lower slot (C.placement.move r.1).axis
    (((C.placement.move r.1).endpointRun r.2.1).lower (C.placement.move r.1).axis)
    (((C.placement.move r.1).endpointRun r.2.1).upper (C.placement.move r.1).axis)
    r.2.2.1.val r.2.2.2.val (ActualCompactCorrectionActive C route r) (actualCompactCorrectionRequestVector C hM route r) K

def differentAxis (run : Fin 4) : Fin 4 := if run = 0 then 1 else 0





end ContinuousRectangleTilings


