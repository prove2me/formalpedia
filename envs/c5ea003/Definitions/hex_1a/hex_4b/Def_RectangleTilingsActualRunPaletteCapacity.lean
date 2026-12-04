-- Prove2me | Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
-- name    : RectangleTilingsActualRunPaletteCapacity
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:55:25.43978+00:00
-- url     : https://prove2.me/theorems/1a4b2feb-0aac-563c-954d-4b4b7241f9d8
-- title:
--   RectangleTilingsActualRunPaletteCapacity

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
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_04.hex_8b.Def_RectangleTilingsProtectedRunPlacement
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity

/-!
# Positive run room from actual regulated face intervals

The face origin is a literal shared lower endpoint. Actual regulated widths
and tangential overlaps, together with one finite slot budget, derive every
room inequality. No full face-room layout is an input.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def actualFacePaletteBase (D E : HalfOpenLatticeBox 4) (face : Fin 4) (level : ℤ) : Site 4 :=
  fun i => if i = face then level else sharedFaceLower D E i

theorem actual_protectedRunFaceRoom {nearFactor gap slots pitch clearance extent : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {U : Finset (Site 4)} {D E : HalfOpenLatticeBox 4}
    (hadj : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (face run : Fin 4) (level start : ℤ) (L : ℕ)
    (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hoverlap : ∀ i ≠ face, sharedFaceLower D E i < sharedFaceUpper D E i)
    (hextent : extent ≤ gap) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots)
    (hinterval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run) :
    ProtectedRunFaceRoom D E (actualFacePaletteBase D E face level) face run
      (extent : ℤ) (pitch : ℤ) (clearance : ℤ) slot.val (fun _ => true) start L := by
  have hadj' := hadj
  obtain ⟨_, u, _, v, _, _, huD, hvE⟩ := hadj
  have hDw := (F.boxAt_width x u face).1
  have hEw := (F.boxAt_width x v face).1
  rw [huD] at hDw
  rw [hvE] at hEw
  have he : (extent : ℤ) ≤ gap := by exact_mod_cast hextent
  have hbase : actualFacePaletteBase D E face level face = level := by simp [actualFacePaletteBase]
  refine ⟨by simpa [actualFacePaletteBase] using hDface,
    by simpa [actualFacePaletteBase] using hEface, ?_, ?_, hinterval, ?_⟩
  · rw [hbase]
    omega
  · rw [hbase]
    omega
  · intro i hiface _
    have hwidth := hadj'.tangent_overlap_gap hnear i (hoverlap i hiface)
    have hf := private_slots_fit_interval (sharedFaceLower D E i) (sharedFaceUpper D E i)
      gap slots pitch clearance hwidth hbudget slot
    have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
    simp only [protectedLaneLower, if_true, actualFacePaletteBase, if_neg hiface]
    simp only [add_mul, one_mul] at hf
    exact ⟨by omega, by omega⟩

theorem actualFacePaletteBase_levels {nearFactor gap A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    {D E : HalfOpenLatticeBox 4} (hD : D ∈ nearbyAssignedBoxes F x A anchor)
    (hE : E ∈ nearbyAssignedBoxes F x A anchor) (face : Fin 4) (level : ℤ)
    (hface : D.upper face = level) (i : Fin 4) :
    actualFacePaletteBase D E face level i ∈ actualEndpointLevels F x A anchor i := by
  apply (mem_actualEndpointLevels F x A anchor i _).mpr
  by_cases hi : i = face
  · subst i
    exact ⟨D, hD, Or.inr (by simpa [actualFacePaletteBase] using hface.symm)⟩
  · simp only [actualFacePaletteBase, if_neg hi]
    by_cases hle : D.lower i ≤ E.lower i
    · exact ⟨E, hE, Or.inl (max_eq_right hle)⟩
    · exact ⟨D, hD, Or.inl (max_eq_left (le_of_not_ge hle))⟩

theorem actual_sharedFace_carrier_near_chart {nearFactor gap A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    {D E B : HalfOpenLatticeBox 4} {face : Fin 4} {level : ℤ}
    (hD : D ∈ nearbyAssignedBoxes F x A anchor) (hE : E ∈ nearbyAssignedBoxes F x A anchor)
    (hfit : FitsOrientedSharedFace D E face level B) {z : Site 4} (hz : z ∈ B.cells) :
    CoordinateDistLE ((A + 3) * F.scale) z anchor := by
  have hnear {C : HalfOpenLatticeBox 4} (hC : C ∈ nearbyAssignedBoxes F x A anchor)
      (hzC : z ∈ C.cells) : CoordinateDistLE ((A + 3) * F.scale) z anchor := by
    obtain ⟨u, hu, huc⟩ := nearbyAssignedBoxes_site_witness F x A anchor hC
    have hzu : CoordinateDistLE (3 * F.scale) z u :=
      actual_coarse_site_near_reference F x u (hu.symm ▸ hzC)
    exact (hzu.triangle huc).mono (by nlinarith)
  by_cases hneg : z face < level
  · exact hnear hD ((hfit.owner_cells hz).1 hneg)
  · exact hnear hE ((hfit.owner_cells hz).2 (by omega))

def CenteredPositiveRunPacket.toActualProtectedPositivePacket
    {nearFactor gap A M a K slots pitch clearance guard : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3}
    {hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    {U : Finset (Site 4)} {D E : HalfOpenLatticeBox 4} (level : ℤ)
    (hadj : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (hD : D ∈ nearbyAssignedBoxes F x A anchor) (hE : E ∈ nearbyAssignedBoxes F x A anchor)
    (hDface : D.upper (run.succAbove (axes 0)) = level)
    (hEface : E.lower (run.succAbove (axes 0)) = level)
    (hoverlap : ∀ i ≠ run.succAbove (axes 0), sharedFaceLower D E i < sharedFaceUpper D E i)
    (hextent : a * M ≤ gap) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots) (hm : m ≤ K)
    (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (hinterval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run (actualFacePaletteBase D E (run.succAbove (axes 0)) level)
        pitch clearance slot.val (fun _ => true)) guard start L hL m) :
    ActualProtectedPositivePacket F x P A (A + 3) (a * M) pitch clearance anchor slot.val
      (.rod (run.succAbove (axes 0)) run) := by
  let center := actualFacePaletteBase D E (run.succAbove (axes 0)) level
  have hcenter : center (run.succAbove (axes 0)) = level := by simp [center, actualFacePaletteBase]
  have hroom := actual_protectedRunFaceRoom hadj hnear (run.succAbove (axes 0)) run level start L
    hDface hEface hoverlap hextent hbudget slot hinterval
  refine ⟨center, packet.toProtectedPositivePacket center pitch clearance slot.val (fun _ => true) hm hwidth,
    actualFacePaletteBase_levels F x anchor hD hE _ level hDface, ?_⟩
  intro k z hz
  have hfit := packet.protected_fits center pitch clearance slot.val (fun _ => true) hm hwidth D E
    hroom.negative_face hroom.positive_face hroom.negative_room hroom.positive_room
    hroom.literal_interval hroom.private_room k
  exact actual_sharedFace_carrier_near_chart F x anchor hD hE hfit hz



end ContinuousRectangleTilings


