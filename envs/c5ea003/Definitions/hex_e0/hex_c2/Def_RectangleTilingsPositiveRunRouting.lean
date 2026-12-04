-- Prove2me | Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
-- name    : RectangleTilingsPositiveRunRouting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:35.563648+00:00
-- url     : https://prove2.me/theorems/e0c2b066-9104-5b56-accb-c77d4e921499
-- title:
--   RectangleTilingsPositiveRunRouting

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges

/-!
# Positive packet requests for actual run routing

Packet counts are fixed for a finite projected charge alphabet before lane
origins, lane gaps or literal normal lengths are selected. Physical owner
identification is certified by explicit coordinate window containment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def faceLevelCharge {d : ℕ} (P : Finset (Box d)) (j : Fin d) (level : ℤ)
    (positive : Bool) (U : Finset (Site d)) : RectangleChargeRing P :=
  finiteRegionCharge P (U.filter (fun u => if positive then level ≤ u j else u j < level))



theorem faceLevelCharge_translate {d : ℕ} (P : Finset (Box d)) (j : Fin d)
    (level : ℤ) (positive : Bool) (U : Finset (Site d)) :
    faceLevelCharge P j level positive (U.image (fun u => (Pi.single j level : Site d) + u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single j level)) *
        faceSideCharge P j positive U := by
  classical
  have he : (U.image (fun u => (Pi.single j level : Site d) + u)).filter
      (fun u => if positive then level ≤ u j else u j < level) =
      (U.filter (fun u => if positive then 0 ≤ u j else u j < 0)).image
        (fun u => (Pi.single j level : Site d) + u) := by
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro u _
    simp only [Pi.add_apply, Pi.single_eq_same]
    cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  unfold faceLevelCharge faceSideCharge
  rw [he, finiteRegionCharge_translate_image]

def projectedAxisShift (P : Finset (Box 3)) (j : Fin 3) (level : ℤ)
    (c : RectangleChargeRing P) : RectangleChargeRing P :=
  (((chargeCoordinate P j) ^ level : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) * c





structure CenteredPositiveRunPacket (P : Finset (Box 4)) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (c : RectangleChargeRing (deleteAxisPalette P i)) (origin : Site 3) (gap : ℕ)
    (start : ℤ) (L : ℕ) (hML : M ∣ L) (m : ℕ) where
  tile : Fin m → ↥P
  box : Fin m → HalfOpenLatticeBox 4
  disjoint : Pairwise fun k l => Disjoint (box k).cells (box l).cells
  normal : ∀ k, (box k).lower i = start ∧ (box k).upper i = start + (L : ℤ)
  grid : ∀ k j, ((tile k).val j : ℤ) ∣ (box k).upper j - (box k).lower j
  fat : ∀ k j, (a : ℤ) ≤ (box k).upper (i.succAbove j) - (box k).lower (i.succAbove j)
  face : ∀ k, -((a * M : ℕ) : ℤ) ≤ (box k).lower (i.succAbove (axes 0)) ∧
    (box k).lower (i.succAbove (axes 0)) ≤ -(a : ℤ) ∧
    (a : ℤ) ≤ (box k).upper (i.succAbove (axes 0)) ∧
    (box k).upper (i.succAbove (axes 0)) ≤ ((a * M : ℕ) : ℤ)
  lane : ∀ k j, j ≠ axes 0 →
    origin j + (k.val : ℤ) * (((a * M : ℕ) : ℤ) + (M : ℤ) + (gap : ℤ)) ≤ (box k).lower (i.succAbove j) ∧
    (box k).upper (i.succAbove j) + (gap : ℤ) ≤
      origin j + ((k.val : ℤ) + 1) * (((a * M : ℕ) : ℤ) + (M : ℤ) + (gap : ℤ))
  tiling : FiniteRegionTiling P ((Finset.univ : Finset (Fin m)).biUnion (fun k => (box k).finsetCells))
  negative : faceSideCharge P (i.succAbove (axes 0)) false
      ((Finset.univ : Finset (Fin m)).biUnion (fun k => (box k).finsetCells)) =
    projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c
  positive : faceSideCharge P (i.succAbove (axes 0)) true
      ((Finset.univ : Finset (Fin m)).biUnion (fun k => (box k).finsetCells)) =
    -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c)





def faceAdjustedChargeCatalogue (Q : Finset (Box 3)) (M : ℕ)
    (W : Finset (RectangleChargeRing Q)) : Finset (RectangleChargeRing Q) := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Fin M)).biUnion
    (fun p => W.image (projectedAxisShift Q p.1 (p.2.val : ℤ)))

theorem TwoAxisCondition.axisShift_mem_faceAdjustedCatalogue {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ Q, ∀ j : Fin 3, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing Q)) (c : RectangleChargeRing Q) (hc : c ∈ W)
    (j : Fin 3) (level : ℤ) : projectedAxisShift Q j level c ∈ faceAdjustedChargeCatalogue Q M W := by
  classical
  have hMp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  let r : Fin M := ⟨(level % (M : ℤ)).toNat, by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg level hMp.ne')
    have hb := Int.emod_lt_of_pos level hMp
    rw [← he] at hb
    exact_mod_cast hb⟩
  have hmod : Int.ModEq (M : ℤ) level (r.val : ℤ) := by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg level hMp.ne')
    simpa only [r, he] using (Int.mod_modEq level (M : ℤ)).symm
  have he := unit_zpow_eq_of_modEq_of_geometricFactor_zero (chargeCoordinate Q j) M
    (hQ.singleAxisCharge_eq_zero j M hM) level (r.val : ℤ) hmod
  unfold faceAdjustedChargeCatalogue
  apply Finset.mem_biUnion.mpr
  refine ⟨(j, r), Finset.mem_univ _, Finset.mem_image.mpr ⟨c, hc, ?_⟩⟩
  unfold projectedAxisShift
  rw [he]



namespace CenteredPositiveRunPacket

variable {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
  {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
  {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
  {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}

def region (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) : Finset (Site 4) :=
  (Finset.univ : Finset (Fin m)).biUnion (fun k => (T.box k).finsetCells)

def shiftedRegion (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m)
    (level : ℤ) : Finset (Site 4) :=
  T.region.image (fun u => (Pi.single (i.succAbove (axes 0)) level : Site 4) + u)





end CenteredPositiveRunPacket

theorem AnchoredBox.finsetCells_translate {d : ℕ} {P : Finset (Box d)}
    (A : AnchoredBox P) (g : Site d) :
    (A.translate g).finsetCells = A.finsetCells.image (fun u => g + u) := by
  classical
  ext u
  constructor
  · intro hu
    refine Finset.mem_image.mpr ⟨u - g, ?_, by abel⟩
    apply (A.mem_finsetCells_iff _).mpr
    apply (A.mem_translate_iff g (u - g)).mp
    have he : g + (u - g) = u := by abel
    rw [he]
    exact ((A.translate g).mem_finsetCells_iff u).mp hu
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    apply ((A.translate g).mem_finsetCells_iff _).mpr
    exact (A.mem_translate_iff g v).mpr ((A.mem_finsetCells_iff v).mp hv)

theorem FiniteRegionTiling.translate_image {d : ℕ} {P : Finset (Box d)} {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) (g : Site d) :
    FiniteRegionTiling P (U.image (fun u => g + u)) := by
  classical
  obtain ⟨tiles, hd, rfl⟩ := h
  refine ⟨tiles.image (AnchoredBox.translate g), ?_, ?_⟩
  · intro B hB C hC hne
    obtain ⟨B, hBmem, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hC
    change Disjoint (B.translate g).finsetCells (C.translate g).finsetCells
    rw [B.finsetCells_translate g, C.finsetCells_translate g]
    exact (Finset.disjoint_image (fun u v he => add_left_cancel he)).mpr
      (hd hBmem hCmem (fun he => hne (he ▸ rfl)))
  · ext u
    constructor
    · intro hu
      obtain ⟨Bg, hBg, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hBg
      rw [B.finsetCells_translate g] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨B, hB, hv⟩, rfl⟩
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨B, hB, hv⟩ := Finset.mem_biUnion.mp hv
      refine Finset.mem_biUnion.mpr ⟨B.translate g, Finset.mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩
      rw [B.finsetCells_translate g]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

theorem CenteredPositiveRunPacket.shifted_tiling
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}
    (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) (level : ℤ) :
    FiniteRegionTiling P (T.shiftedRegion level) := T.tiling.translate_image _

/-- Concrete coordinate windows sufficient to put a crossing box into
exactly its prescribed negative and positive coarse owners. -/
structure FitsOrientedSharedFace {d : ℕ} (D E : HalfOpenLatticeBox d) (j : Fin d)
    (level : ℤ) (B : HalfOpenLatticeBox d) : Prop where
  negative_face : D.upper j = level
  positive_face : E.lower j = level
  negative_room : D.lower j ≤ B.lower j
  positive_room : B.upper j ≤ E.upper j
  tangent : ∀ k ≠ j, max (D.lower k) (E.lower k) ≤ B.lower k ∧
    B.upper k ≤ min (D.upper k) (E.upper k)

theorem FitsOrientedSharedFace.owner_cells {d : ℕ} {D E B : HalfOpenLatticeBox d}
    {j : Fin d} {level : ℤ} (h : FitsOrientedSharedFace D E j level B)
    {u : Site d} (hu : u ∈ B.cells) :
    (u j < level → u ∈ D.cells) ∧ (level ≤ u j → u ∈ E.cells) := by
  constructor
  · intro hneg k
    by_cases hkj : k = j
    · subst k
      exact ⟨h.negative_room.trans (hu j).1, by rw [h.negative_face]; exact hneg⟩
    · have hk := h.tangent k hkj
      have hu := hu k
      omega
  · intro hpos k
    by_cases hkj : k = j
    · subst k
      exact ⟨by rw [h.positive_face]; exact hpos, (hu j).2.trans_le h.positive_room⟩
    · have hk := h.tangent k hkj
      have hu := hu k
      omega

structure PairedOwnerPlacement {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) (D E : HalfOpenLatticeBox d) (j : Fin d) (level : ℤ) : Prop where
  distinct : D ≠ E
  negative : ∀ u ∈ U, u j < level → F.boxAt x u = D
  positive : ∀ u ∈ U, level ≤ u j → F.boxAt x u = E





















def projectedLatticeBox (B : HalfOpenLatticeBox 4) (i : Fin 4) : HalfOpenLatticeBox 3 :=
  ⟨Fin.removeNth i B.lower, Fin.removeNth i B.upper⟩

theorem projectedRegionSlice_box (B : HalfOpenLatticeBox 4) (i : Fin 4) (z : ℤ)
    (hz : B.lower i ≤ z ∧ z < B.upper i) :
    projectedRegionSlice i z (runGeometryCells B) = (projectedLatticeBox B i).finsetCells := by
  ext v
  rw [mem_projectedRegionSlice, mem_runGeometryCells, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hv j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using hv (i.succAbove j)
  · intro hv j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using hv k

theorem projectedRegionSlice_box_empty (B : HalfOpenLatticeBox 4) (i : Fin 4) (z : ℤ)
    (hz : ¬ (B.lower i ≤ z ∧ z < B.upper i)) :
    projectedRegionSlice i z (runGeometryCells B) = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false, mem_projectedRegionSlice, mem_runGeometryCells]
  intro hv
  apply hz
  simpa only [Fin.insertNth_apply_same] using hv i

/-- Every literal actual run-owner slice charge belongs to the fixed
three-dimensional box catalogue, including all empty intersections. -/
theorem actual_owner_slice_charge_mem_catalogue {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (B D : HalfOpenLatticeBox 4) (hD : ∃ u, F.boxAt x u = D) (i : Fin 4) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P i)
      (projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells B) D)) ∈
      boxChargeCatalogueThree (deleteAxisPalette P i) M := by
  classical
  let Q := deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ A ∈ Q, ∀ j : Fin 3, (A j : ℕ) ∣ M := by
    intro A hA j
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    exact hM C hC (i.succAbove j)
  rw [actualCarrierFragment_eq_inter F x _ hD, ← runGeometryCells_literalBoxIntersection]
  by_cases hz : (literalBoxIntersection B D).lower i ≤ z ∧ z < (literalBoxIntersection B D).upper i
  · rw [projectedRegionSlice_box _ _ _ hz]
    exact hQ.latticeBoxCharge_mem_catalogue_three M hMpos hMQ _
  · rw [projectedRegionSlice_box_empty _ _ _ hz]
    simp only [finiteRegionCharge, Finset.sum_empty]
    exact Finset.mem_insert_self _ _

theorem actual_subcarrier_slots_card_le {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (B : HalfOpenLatticeBox d)
    (hB : B.cells ⊆ (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox.cells)
    (A : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale) :
    (actualCarrierSlots F x (runGeometryCells B)).card ≤ actualCoarseChartBound d (4 + A) := by
  classical
  have hs : actualCarrierSlots F x (runGeometryCells B) ⊆ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox) := by
    intro D hD
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr (hB ((mem_runGeometryCells _ _).mp hz)), rfl⟩
  exact (Finset.card_le_card hs).trans (localCatalogueFamily_slots_card_le F x R phase reach margin
    hexcl owner q hmesh hreach A hscale hreachScale)

/-- The owner count for a real selected run's physical slice is derived
from the actual coarse chart, independently of the run length and scale. -/
theorem actual_run_slice_slot_card_le {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (hMpos : 0 < M) (i : Fin 4) (hi : T.tails i ≠ 0)
    (A : ℕ) (hscale : ∀ k, (R k : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale) :
    Fintype.card (CommonIntervalSlot F x (T.rod i) i) ≤ actualCoarseChartBound 4 (4 + A) := by
  have hLpos := Nat.mul_pos hMpos (Nat.pos_of_ne_zero hi)
  have ha : (T.rod i).lower i ≤ (T.rod i).lower i ∧ (T.rod i).lower i < (T.rod i).upper i := by
    refine ⟨le_rfl, ?_⟩
    rw [T.rod_normal_length i]
    exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  rw [Fintype.card_coe]
  apply actual_subcarrier_slots_card_le F x R phase reach margin hexcl owner q hmesh hreach
    (literalSliceBox (T.rod i) i ((T.rod i).lower i)) _ A hscale hreachScale
  intro z hz
  exact T.rod_subset i ((mem_literalSliceBox _ _ _ ha z).mp hz).1



end ContinuousRectangleTilings


