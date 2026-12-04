-- Prove2me | Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
-- name    : RectangleTilingsFiniteInterfaceLoads
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:52.476064+00:00
-- url     : https://prove2.me/theorems/7d6f44f1-1b62-5141-9e3a-0f828cfdcaa6
-- title:
--   RectangleTilingsFiniteInterfaceLoads

import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Finite interface loads from actual owner catalogues

Incoming owners are counted from the physical support of actual merged
carriers. Catalogue/slot/core-or-axis labels then give an explicit finite
bound for charge descriptions, including owners adjacent to the target.
This does not assert a positive routing or placement of those descriptions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def nearbyAssignedBoxes {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) : Finset (HalfOpenLatticeBox d) := by
  classical
  exact ((latticeCube d (A * F.scale)).image (fun delta => center + delta)).image (F.boxAt x)

theorem nearbyAssignedBoxes_mem {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center w : Site d) (hw : CoordinateDistLE (A * F.scale) w center) :
    F.boxAt x w ∈ nearbyAssignedBoxes F x A center := by
  classical
  exact Finset.mem_image.mpr ⟨w, Finset.mem_image.mpr ⟨w - center,
    (coordinateDistLE_iff_sub_mem_cube w center).mp hw, by abel⟩, rfl⟩

theorem nearbyAssignedBoxes_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ) (center : Site d) :
    (nearbyAssignedBoxes F x A center).card ≤ actualCoarseChartBound d A := by
  classical
  apply F.nearby_actual_boxes_card_le x A center
  intro C hC
  obtain ⟨w, hw, hwC⟩ := Finset.mem_image.mp hC
  obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨_, hwC, ?_⟩
  intro i
  simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i

theorem nearbyAssignedBoxes_lower_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ) (center : Site d)
    {C : HalfOpenLatticeBox d} (hC : C ∈ nearbyAssignedBoxes F x A center) :
    F.boxAt x C.lower = C := by
  classical
  obtain ⟨w, _, hwC⟩ := Finset.mem_image.mp hC
  have hlow : C.lower ∈ (F.boxAt x w).cells := by
    intro i
    have hwide := (F.boxAt_width x w i).1
    rw [hwC] at hwide ⊢
    exact ⟨le_rfl, by have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _; omega⟩
  exact (F.boxAt_agrees_on_box x hlow).trans hwC

theorem actual_coarse_site_near_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (owner : Site d)
    {z : Site d} (hz : z ∈ (F.boxAt x owner).cells) : CoordinateDistLE (3 * F.scale) z owner := by
  intro i
  have hzi := hz i
  have hoi := F.boxAt_contains x owner i
  have hwide := (F.boxAt_width x owner i).2
  rw [abs_le]
  change -(3 * (F.scale : ℤ)) ≤ z i - owner i ∧ z i - owner i ≤ 3 * (F.scale : ℤ)
  constructor <;> omega

/-- Every actual source lower corner of a merged carrier meeting a target
coarse owner is within five coarse scales of its reference site. -/
theorem incoming_carrier_owner_near {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (owner u : Site d) (B : MacroIndexBlock d)
    (hwidth : B.WidthAtMost 1) (hlow : B.lower = 0)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) {z : Site d}
    (hz : z ∈ (macroCarrierBox R phase (macroIndexBlockTranslate u B)).cells)
    (hzOwner : z ∈ (F.boxAt x owner).cells) :
    CoordinateDistLE (5 * F.scale) (periodicGridAnchor R phase u) owner := by
  have hwidth' : (macroIndexBlockTranslate u B).WidthAtMost 1 := by
    intro i
    have hi := hwidth i
    change u i + B.upper i - (u i + B.lower i) ≤ (1 : ℤ)
    omega
  have hlow' : (macroIndexBlockTranslate u B).lower = u := by
    change u + B.lower = u
    rw [hlow, add_zero]
  have hnear := macroCarrierBox_point_near_lower R phase hwidth' hmesh hz
  rw [hlow'] at hnear
  have ht := hnear.symm.triangle (actual_coarse_site_near_reference F x owner hzOwner)
  simpa only [show 2 * F.scale + 3 * F.scale = 5 * F.scale by omega] using ht

/-- Adjacent-owner contributions cannot escape the explicitly bounded
incoming chart. The catalogue carrier is used with its real owner domain. -/
theorem catalogue_source_owner_mem_incoming_chart {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (source target : Site d)
    (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (q : ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase source)
      (ownerIncidenceCuts chart R phase)))
    (t : Offset (ownerJointCatalogue F x R phase reach margin
      (actualOwnerIndexDomain F x R phase source) chart hexcl q).family.count)
    {z : Site d}
    (hz : z ∈ ((ownerJointCatalogue F x R phase reach margin
      (actualOwnerIndexDomain F x R phase source) chart hexcl q).family.copyBox t).cells)
    (hzTarget : z ∈ (F.boxAt x target).cells) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 target := by
  classical
  let T := ownerJointCatalogue F x R phase reach margin (actualOwnerIndexDomain F x R phase source) chart hexcl q
  let u := T.lower + offsetVector t
  have huS := T.index_mem t
  have huDomain := (Finset.mem_filter.mp huS).1
  have huOwner := (mem_actualOwnerIndexDomain F x R phase source u).mp huDomain
  have hlabel : F.boxAt x (periodicGridAnchor R phase u) = F.boxAt x source :=
    F.boxAt_agrees_on_box x huOwner
  have hzCarrier : z ∈ (macroCarrierBox R phase (macroIndexBlockTranslate u T.shape)).cells := by
    change z ∈ (T.family.copyBox t).cells at hz
    rw [T.copy_box t] at hz
    exact hz
  have hnear := incoming_carrier_owner_near F x R phase target u T.shape T.shape_width T.shape_lower
    hmesh hzCarrier hzTarget
  rw [← hlabel]
  exact nearbyAssignedBoxes_mem F x 5 target _ hnear

def localWitnessBoxes {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach : ℕ) (owner : Site d) :
    Finset (HalfOpenLatticeBox d) :=
  actualWitnessChart (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner))

abbrev LocalInterfaceLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner : Site d) :=
  ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase)) ×
      ↥(localWitnessBoxes F x R phase reach owner) × Fin (d + 1)

abbrev IncomingInterfaceLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :=
  Σ owner : ↥(nearbyAssignedBoxes F x 5 target),
    LocalInterfaceLabel F x R phase reach margin owner.val.lower

def interfaceCatalogueBound (d B : ℕ) : ℕ :=
  (12 * d * actualCoarseChartBound d (4 + B) + 1) ^ d *
    (4 * actualCoarseChartBound d (4 + B) + 1) ^ d

def localInterfaceLoadBound (d B : ℕ) : ℕ :=
  interfaceCatalogueBound d B * actualCoarseChartBound d (4 + B) * (d + 1)

def incomingInterfaceLoadBound (d B : ℕ) : ℕ :=
  actualCoarseChartBound d 5 * localInterfaceLoadBound d B

















abbrev LocalClassIndex {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner : Site d) :=
  ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase))

abbrev localCatalogueFamily {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner) :=
  ownerJointCatalogue F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (localWitnessBoxes F x R phase reach owner) hexcl q















end ContinuousRectangleTilings


