-- Prove2me | Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
-- name    : RectangleTilingsRunRequestTransport
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:23:01.970864+00:00
-- url     : https://prove2.me/theorems/3fb1ee55-095d-5aea-98a5-264223dbf2c3
-- title:
--   RectangleTilingsRunRequestTransport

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
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles

/-!
# Physical transport of actual run-request charts

Matching normalized coarse charts determine literal translated owner
boxes. Macro phases translate with their Euclidean index carry, so the
same physical certificates can be reused without absolute-coordinate
choices.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem HalfOpenLatticeBox.translate_add {d : ℕ} (B : HalfOpenLatticeBox d) (g h : Site d) :
    (B.translate g).translate h = B.translate (h + g) := by
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals simp only [HalfOpenLatticeBox.translate, Pi.add_apply]; omega

theorem HalfOpenLatticeBox.translate_zero {d : ℕ} (B : HalfOpenLatticeBox d) : B.translate 0 = B := by
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals simp only [HalfOpenLatticeBox.translate, zero_add]

theorem normalizedCoarseChartCode_box_transport {d nearFactor gap L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    {delta : Site d} (hdelta : delta ∈ latticeCube d L) :
    F.boxAt y (q + delta) = (F.boxAt x (p + delta)).translate (q - p) := by
  have h := congrArg (fun c => decodeRelativeBox (c ⟨delta, hdelta⟩)) he
  change decodeRelativeBox (normalizedCoarseChartCode F L x p ⟨delta, hdelta⟩) =
    decodeRelativeBox (normalizedCoarseChartCode F L y q ⟨delta, hdelta⟩) at h
  rw [normalizedCoarseChartCode_decodes, normalizedCoarseChartCode_decodes] at h
  have ht := congrArg (fun B : HalfOpenLatticeBox d => B.translate q) h
  unfold normalizedCoarseBox at ht
  change ((F.boxAt x (p + delta)).translate (-p)).translate q =
    ((F.boxAt y (q + delta)).translate (-q)).translate q at ht
  rw [HalfOpenLatticeBox.translate_add, HalfOpenLatticeBox.translate_add,
    show q + -q = 0 by abel, HalfOpenLatticeBox.translate_zero] at ht
  simpa only [sub_eq_add_neg] using ht.symm

theorem normalizedCoarseChartCode_site_transport {d nearFactor gap L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    {u : Site d} (hu : CoordinateDistLE L u p) :
    F.boxAt y (q - p + u) = (F.boxAt x u).translate (q - p) := by
  have hd := (coordinateDistLE_iff_sub_mem_cube u p).mp hu
  have h := normalizedCoarseChartCode_box_transport F he hd
  simpa only [add_sub_cancel, show p + (u - p) = u by abel,
    show q + (u - p) = q - p + u by abel] using h



theorem ceilGridIndex_add_multiple {mesh : ℤ} (hm : 0 < mesh) (threshold carry : ℤ) :
    ceilGridIndex mesh (threshold + carry * mesh) = carry + ceilGridIndex mesh threshold := by
  apply le_antisymm
  · apply (ceilGridIndex_le_iff hm).mpr
    have h := (ceilGridIndex_le_iff hm).mp (le_refl (ceilGridIndex mesh threshold))
    nlinarith
  · have h := (ceilGridIndex_le_iff hm).mp (le_refl (ceilGridIndex mesh (threshold + carry * mesh)))
    have hle : ceilGridIndex mesh threshold ≤ ceilGridIndex mesh (threshold + carry * mesh) - carry :=
      (ceilGridIndex_le_iff hm).mpr (by nlinarith)
    omega

theorem gridIndexWindow_translate_phase {d : ℕ} (R : Box d) (phase : Offset R)
    (g : Site d) (B : HalfOpenLatticeBox d) :
    gridIndexWindow R (translateRunPhase R g phase) (B.translate g) =
      (gridIndexWindow R phase B).translate (translateRunIndexCarry R g phase) := by
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals
    have hp : (0 : ℤ) < (R i : ℤ) := by exact_mod_cast (R i).property
    have ha := congrFun (periodicGridAnchor_translateRunPhase R g 0 phase) i
    simp only [zero_add, periodicGridAnchor, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero] at ha
    have hthreshold (a : ℤ) : g i + a - offsetVector (translateRunPhase R g phase) i =
        (a - offsetVector phase i) + translateRunIndexCarry R g phase i * (R i : ℤ) := by omega
    simp only [gridIndexWindow, HalfOpenLatticeBox.translate, Pi.add_apply]
    rw [hthreshold, ceilGridIndex_add_multiple hp]

theorem actualOwnerIndexDomain_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (g owner : Site d) (howner : F.boxAt y (g + owner) = (F.boxAt x owner).translate g) :
    actualOwnerIndexDomain F y R (translateRunPhase R g phase) (g + owner) =
      (actualOwnerIndexDomain F x R phase owner).translate (translateRunIndexCarry R g phase) := by
  unfold actualOwnerIndexDomain
  rw [howner, gridIndexWindow_translate_phase]

theorem runGeometryCells_translate_image {d : ℕ} (B : HalfOpenLatticeBox d) (c : Site d) :
    runGeometryCells (B.translate c) = (runGeometryCells B).image (fun u => c + u) := by
  ext w
  constructor
  · intro hw
    refine Finset.mem_image.mpr ⟨w - c, ?_, by abel⟩
    rw [mem_runGeometryCells, ← B.mem_translate_iff c (w - c)]
    simpa only [show c + (w - c) = w by abel] using (mem_runGeometryCells _ _).mp hw
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_runGeometryCells, B.mem_translate_iff]
    exact (mem_runGeometryCells _ _).mp hu

theorem ownerProfileOrigins_translate_image {d : ℕ} (B : HalfOpenLatticeBox d) (c : Site d) :
    ownerProfileOrigins (B.translate c) = (ownerProfileOrigins B).image (fun u => c + u) := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, hd⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨delta, hdelta, rfl⟩ := Finset.mem_image.mp hd
    rw [runGeometryCells_translate_image] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨v + delta, mem_ownerProfileOrigins B hv hdelta, by abel⟩
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v, hv, hd⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨delta, hdelta, rfl⟩ := Finset.mem_image.mp hd
    apply Finset.mem_biUnion.mpr
    refine ⟨c + v, ?_, Finset.mem_image.mpr ⟨delta, hdelta, by abel⟩⟩
    rw [runGeometryCells_translate_image]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

/-- Only the literal finite witness-sampling sites need to agree. -/
theorem actualWitnessChart_transport {d : ℕ}
    (boxes boxes' : Site d → HalfOpenLatticeBox d) (R : Box d) (phase : Offset R)
    (g : Site d) (reach : ℕ) (origins : Finset (Site d))
    (hboxes : ∀ u ∈ origins, ∀ z ∈ latticeCube d reach,
      boxes' (g + (periodicGridAnchor R phase u + z)) = (boxes (periodicGridAnchor R phase u + z)).translate g) :
    actualWitnessChart boxes' R (translateRunPhase R g phase) reach
      (origins.image (fun u => translateRunIndexCarry R g phase + u)) =
      (actualWitnessChart boxes R phase reach origins).image (fun B => B.translate g) := by
  have hanchor (u z : Site d) :
      periodicGridAnchor R (translateRunPhase R g phase) (translateRunIndexCarry R g phase + u) + z =
        g + (periodicGridAnchor R phase u + z) := by
    rw [add_comm (translateRunIndexCarry R g phase) u, periodicGridAnchor_translateRunPhase]
    abel
  ext C
  constructor
  · intro hC
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    rw [hanchor, hboxes v hv z hz]
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨_, ?_, rfl⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  · intro hC
    obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
    subst C
    unfold actualWitnessChart at hB
    obtain ⟨w, hw, hwB⟩ := Finset.mem_image.mp hB
    subst B
    obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    rw [← hboxes u hu z hz]
    refine Finset.mem_image.mpr ⟨_, ?_, congrArg boxes' (hanchor u z)⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
      Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩

theorem localWitnessBoxes_transport_of_normalized_code {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L) :
    localWitnessBoxes F y R (translateRunPhase R (q - p) phase) reach (q - p + owner) =
      (localWitnessBoxes F x R phase reach owner).image (fun B => B.translate (q - p)) := by
  have hownerL : CoordinateDistLE L owner p := howner.mono (by omega)
  have hb := normalizedCoarseChartCode_site_transport F he hownerL
  unfold localWitnessBoxes
  rw [actualOwnerIndexDomain_transport F x y R phase (q - p) owner hb,
    ownerProfileOrigins_translate_image]
  apply actualWitnessChart_transport
  intro u hu z hz
  apply normalizedCoarseChartCode_site_transport F he
  have hzdist : CoordinateDistLE reach (periodicGridAnchor R phase u + z) (periodicGridAnchor R phase u) := by
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube z).mp hz i
  exact ((hzdist.triangle (actual_owner_profile_origins_near F x R phase owner hmesh u hu)).triangle howner).mono hL

theorem faceWitnessWindow_translate {d : ℕ} (R : Box d) (B : HalfOpenLatticeBox d)
    (g : Site d) (i : Fin d) (upper : Bool) (reach margin : ℕ) :
    faceWitnessWindow R (B.translate g) i upper reach margin =
      (faceWitnessWindow R B i upper reach margin).translate g := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    cases upper <;> by_cases hji : j = i
    all_goals
      simp only [faceWitnessWindow, physicalFaceLevel, adjacentFaceCoordinate,
        HalfOpenLatticeBox.translate, Pi.add_apply, Bool.false_eq_true, ↓reduceIte, hji]
      all_goals subst_vars; omega

theorem actualMarkIndexWindows_translate {d : ℕ} (R : Box d) (phase : Offset R)
    (chart : Finset (HalfOpenLatticeBox d)) (g : Site d) (reach margin : ℕ) :
    actualMarkIndexWindows (chart.image (fun B => B.translate g)) R (translateRunPhase R g phase) reach margin =
      (actualMarkIndexWindows chart R phase reach margin).image
        (fun B => B.translate (translateRunIndexCarry R g phase)) := by
  simp only [actualMarkIndexWindows, Finset.biUnion_image, Finset.image_biUnion, Finset.image_image]
  apply Finset.biUnion_congr rfl
  intro B _
  apply Finset.image_congr
  intro pair _
  change gridIndexWindow R (translateRunPhase R g phase) (faceWitnessWindow R (B.translate g) pair.1 pair.2 reach margin) =
    (gridIndexWindow R phase (faceWitnessWindow R B pair.1 pair.2 reach margin)).translate (translateRunIndexCarry R g phase)
  rw [faceWitnessWindow_translate, gridIndexWindow_translate_phase]

theorem shiftedWindowCuts_translate_mem {d : ℕ} (windows : Finset (HalfOpenLatticeBox d))
    (c : Site d) (i : Fin d) (k : ℤ) :
    k ∈ shiftedWindowCuts (windows.image (fun B => B.translate c)) i ↔
      k - c i ∈ shiftedWindowCuts windows i := by
  simp only [shiftedWindowCuts, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hk⟩
    refine ⟨B, hB, ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    omega
  · rintro ⟨B, hB, hk⟩
    refine ⟨B.translate c, ⟨B, hB, rfl⟩, ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    omega

theorem ownerMarkCuts_transport_of_normalized_code {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L) (i : Fin d) (k : ℤ) :
    k ∈ ownerMarkCuts F y R (translateRunPhase R (q - p) phase) reach margin
      (actualOwnerIndexDomain F y R (translateRunPhase R (q - p) phase) (q - p + owner)) i ↔
      k - translateRunIndexCarry R (q - p) phase i ∈
        ownerMarkCuts F x R phase reach margin (actualOwnerIndexDomain F x R phase owner) i := by
  unfold ownerMarkCuts
  change k ∈ shiftedWindowCuts (actualMarkIndexWindows
    (localWitnessBoxes F y R (translateRunPhase R (q-p) phase) reach (q-p+owner)) R
      (translateRunPhase R (q-p) phase) reach margin) i ↔ _
  rw [localWitnessBoxes_transport_of_normalized_code F he R phase owner hmesh howner hL,
    actualMarkIndexWindows_translate, shiftedWindowCuts_translate_mem]
  rfl

theorem carrierEndpointCuts_translate_mem {d : ℕ} (R : Box d) (phase : Offset R)
    (B : HalfOpenLatticeBox d) (g : Site d) (i : Fin d) (k : ℤ) :
    k ∈ carrierEndpointCuts (offsetVector (translateRunPhase R g phase) i) (R i : ℤ)
      ((B.translate g).lower i) ((B.translate g).upper i) ↔
      k - translateRunIndexCarry R g phase i ∈
        carrierEndpointCuts (offsetVector phase i) (R i : ℤ) (B.lower i) (B.upper i) := by
  have hp : (0 : ℤ) < (R i : ℤ) := by exact_mod_cast (R i).property
  have ha := congrFun (periodicGridAnchor_translateRunPhase R g 0 phase) i
  simp only [zero_add, periodicGridAnchor, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero] at ha
  have hthreshold (a : ℤ) :
      (g i + a - offsetVector (translateRunPhase R g phase) i) / (R i : ℤ) =
        (a - offsetVector phase i) / (R i : ℤ) + translateRunIndexCarry R g phase i := by
    rw [show g i + a - offsetVector (translateRunPhase R g phase) i =
      (a - offsetVector phase i) + translateRunIndexCarry R g phase i * (R i : ℤ) by omega,
      Int.add_mul_ediv_right _ _ hp.ne']
  simp only [carrierEndpointCuts, HalfOpenLatticeBox.translate, Pi.add_apply, hthreshold,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem ownerIncidenceCuts_translate_mem {d : ℕ} (R : Box d) (phase : Offset R)
    (chart : Finset (HalfOpenLatticeBox d)) (g : Site d) (i : Fin d) (k : ℤ) :
    k ∈ ownerIncidenceCuts (chart.image (fun B => B.translate g)) R (translateRunPhase R g phase) i ↔
      k - translateRunIndexCarry R g phase i ∈ ownerIncidenceCuts chart R phase i := by
  simp only [ownerIncidenceCuts, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hk⟩
    exact ⟨B, hB, (carrierEndpointCuts_translate_mem R phase B g i k).mp hk⟩
  · rintro ⟨B, hB, hk⟩
    exact ⟨B.translate g, ⟨B, hB, rfl⟩, (carrierEndpointCuts_translate_mem R phase B g i k).mpr hk⟩

theorem coarseFaceAdjacent_translate_iff {d : ℕ}
    (boxes boxes' : Site d → HalfOpenLatticeBox d) (g w : Site d) (i : Fin d) (upper : Bool)
    (hb : boxes' (g + w) = (boxes w).translate g) :
    CoarseFaceAdjacent boxes' (g + w) i upper ↔ CoarseFaceAdjacent boxes w i upper := by
  simp only [CoarseFaceAdjacent, hb, (boxes w).mem_translate_iff]
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, HalfOpenLatticeBox.translate, Pi.add_apply]
  all_goals constructor <;> rintro ⟨hm, he⟩ <;> exact ⟨hm, by omega⟩

theorem coarseFaceLevel_translate {d : ℕ}
    (boxes boxes' : Site d → HalfOpenLatticeBox d) (g w : Site d) (i : Fin d) (upper : Bool)
    (hb : boxes' (g + w) = (boxes w).translate g) :
    coarseFaceLevel boxes' (g + w) i upper = g i + coarseFaceLevel boxes w i upper := by
  cases upper <;> simp only [coarseFaceLevel, hb, Bool.false_eq_true, ↓reduceIte,
    HalfOpenLatticeBox.translate, Pi.add_apply]

theorem macroGridFaceMarked_transport_iff {d : ℕ}
    (boxes boxes' : Site d → HalfOpenLatticeBox d) (R : Box d) (phase : Offset R)
    (g u : Site d) (reach margin : ℕ)
    (hboxes : ∀ w, CoordinateDistLE reach w (periodicGridAnchor R phase u) →
      boxes' (g + w) = (boxes w).translate g) (i : Fin d) :
    MacroGridFaceMarked boxes' R (translateRunPhase R g phase) reach margin
      (translateRunIndexCarry R g phase + u) i ↔ MacroGridFaceMarked boxes R phase reach margin u i := by
  have hanchor : periodicGridAnchor R (translateRunPhase R g phase) (translateRunIndexCarry R g phase + u) =
      g + periodicGridAnchor R phase u := by
    rw [add_comm (translateRunIndexCarry R g phase) u, periodicGridAnchor_translateRunPhase]
  have hplane : offsetVector (translateRunPhase R g phase) i +
      ((translateRunIndexCarry R g phase + u) i + 1) * (R i : ℤ) =
        g i + (offsetVector phase i + (u i + 1) * (R i : ℤ)) := by
    have ha := congrFun hanchor i
    simp only [periodicGridAnchor, Pi.add_apply] at ha
    simp only [Pi.add_apply]
    nlinarith
  constructor
  · rintro ⟨v, upper, hadj, hnear, hmargin⟩
    let w := v - g
    have hv : g + w = v := by dsimp [w]; abel
    have hnear' : CoordinateDistLE reach w (periodicGridAnchor R phase u) := by
      apply (CoordinateDistLE.add_left_iff g _ _).mp
      rw [hv, ← hanchor]
      exact hnear
    have hb := hboxes w hnear'
    refine ⟨w, upper, ?_, hnear', ?_⟩
    · exact (coarseFaceAdjacent_translate_iff boxes boxes' g w i upper hb).mp (hv.symm ▸ hadj)
    · rw [← hv, coarseFaceLevel_translate boxes boxes' g w i upper hb, hplane] at hmargin
      simpa only [add_sub_add_left_eq_sub] using hmargin
  · rintro ⟨w, upper, hadj, hnear, hmargin⟩
    have hb := hboxes w hnear
    refine ⟨g + w, upper, (coarseFaceAdjacent_translate_iff boxes boxes' g w i upper hb).mpr hadj, ?_, ?_⟩
    · rw [hanchor]
      exact (CoordinateDistLE.add_left_iff g _ _).mpr hnear
    · rw [coarseFaceLevel_translate boxes boxes' g w i upper hb, hplane]
      simpa only [add_sub_add_left_eq_sub] using hmargin

theorem actual_owner_marks_transport_of_normalized_code {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L)
    {u : Site d} (hu : u ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) (i : Fin d) :
    MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q - p) phase) reach margin
      (translateRunIndexCarry R (q - p) phase + u) i ↔
      MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
  apply macroGridFaceMarked_transport_iff
  intro w hw
  apply normalizedCoarseChartCode_site_transport F he
  exact ((hw.triangle (actual_owner_profile_origins_near F x R phase owner hmesh u hu)).triangle howner).mono hL

theorem mergedLowerCorner_pullback_iff {d : ℕ} (mark : Site d → Fin d → Prop) (c u : Site d) :
    MergedLowerCorner (pullbackMark c mark) u ↔ MergedLowerCorner mark (c + u) := by
  constructor
  · intro h v hv i
    have hv' : MacroMergeEquivalent (pullbackMark c mark) u (v - c) := by
      apply (macroMergeEquivalent_pullback_iff c mark u (v - c)).mpr
      simpa only [show c + (v - c) = v by abel] using hv
    have hi := h (v - c) hv' i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    omega
  · intro h v hv i
    have hi := h (c + v) ((macroMergeEquivalent_pullback_iff c mark u v).mp hv) i
    simpa only [Pi.add_apply, add_le_add_iff_left] using hi

theorem actual_owner_lowerCorner_transport_of_normalized_code {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L)
    (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q-p) phase) reach margin))
    {u : Site d} (hu : u ∈ runGeometryCells (actualOwnerIndexDomain F x R phase owner)) :
    MergedLowerCorner (MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q-p) phase) reach margin)
      (translateRunIndexCarry R (q-p) phase + u) ↔
      MergedLowerCorner (MacroGridFaceMarked (F.boxAt x) R phase reach margin) u := by
  rw [← mergedLowerCorner_pullback_iff]
  have hlocal (v : Site d) (hv : CoordinateDistLE 1 u v) (i : Fin d) :
      MacroGridFaceMarked (F.boxAt x) R phase reach margin v i ↔
        pullbackMark (translateRunIndexCarry R (q-p) phase)
          (MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q-p) phase) reach margin) v i := by
    have hd := (coordinateDistLE_iff_sub_mem_cube v u).mp hv.symm
    have hvo : v ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) := by
      simpa only [show u + (v-u) = v by abel] using mem_ownerProfileOrigins _ hu hd
    exact (actual_owner_marks_transport_of_normalized_code F he R phase margin owner hmesh howner hL hvo i).symm
  have hequiv (v : Site d) := macroMergeEquivalent_iff_of_local_marks hx
    (hy.pullback (translateRunIndexCarry R (q-p) phase)) u hlocal v
  unfold MergedLowerCorner
  simp_rw [← hequiv]

theorem anchorIntervalRank_translate_mem (old new : Finset ℤ) (c n : ℤ)
    (hm : ∀ k, k ∈ new ↔ k-c ∈ old) : anchorIntervalRank new (c+n) = anchorIntervalRank old n := by
  have h := anchorIntervalRank_rebase old new (-c) (c+n) (fun k => by simpa only [sub_eq_add_neg] using hm k)
  simpa only [show c+n+-c = n by omega] using h

def ownerJointRankCode {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner u : Site d) :
    (Fin d → ℕ) × (Fin d → ℕ) :=
  ((fun i => anchorIntervalRank (ownerMarkCuts F x R phase reach margin (actualOwnerIndexDomain F x R phase owner) i) (u i)),
   fun i => anchorIntervalRank (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase i) (u i))

theorem ownerJointRankCode_transport_of_normalized_code {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L) (u : Site d) :
    ownerJointRankCode F y R (translateRunPhase R (q-p) phase) reach margin (q-p+owner)
      (translateRunIndexCarry R (q-p) phase + u) = ownerJointRankCode F x R phase reach margin owner u := by
  apply Prod.ext <;> funext i
  · apply anchorIntervalRank_translate_mem
    exact ownerMarkCuts_transport_of_normalized_code F he R phase margin owner hmesh howner hL i
  · apply anchorIntervalRank_translate_mem
    intro k
    rw [localWitnessBoxes_transport_of_normalized_code F he R phase owner hmesh howner hL]
    exact ownerIncidenceCuts_translate_mem R phase _ (q-p) i k

abbrev ActualOwnerJointLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner : Site d) :=
  ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase))

def jointLabelRankCode {d : ℕ} {markCuts incidenceCuts : Fin d → Finset ℤ}
    (label : JointAnchorLabel markCuts incidenceCuts) : (Fin d → ℕ) × (Fin d → ℕ) :=
  ((fun i => (label.1 i).val), fun i => (label.2 i).val)

theorem exists_actualOwnerJointLabel_transport {d nearFactor gap L S reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (howner : CoordinateDistLE S owner p) (hL : reach + 4 * F.scale + S ≤ L)
    (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q-p) phase) reach margin))
    (label : ActualOwnerJointLabel F x R phase reach margin owner) :
    ∃ label' : ActualOwnerJointLabel F y R (translateRunPhase R (q-p) phase) reach margin (q-p+owner),
      jointLabelRankCode label'.val = jointLabelRankCode label.val := by
  obtain ⟨u, hu, hulabel⟩ := Finset.mem_image.mp label.property
  obtain ⟨huI, huLower⟩ := Finset.mem_filter.mp hu
  have hb := normalizedCoarseChartCode_site_transport F he (howner.mono (by omega))
  have hdomain := actualOwnerIndexDomain_transport F x y R phase (q-p) owner hb
  have huI' : translateRunIndexCarry R (q-p) phase + u ∈
      runGeometryCells (actualOwnerIndexDomain F y R (translateRunPhase R (q-p) phase) (q-p+owner)) := by
    rw [hdomain, runGeometryCells_translate_image]
    exact Finset.mem_image.mpr ⟨u, huI, rfl⟩
  have huLower' := (actual_owner_lowerCorner_transport_of_normalized_code F he R phase margin owner
    hmesh howner hL hx hy huI).mpr huLower
  let label' := jointAnchorLabel
    (ownerMarkCuts F y R (translateRunPhase R (q-p) phase) reach margin
      (actualOwnerIndexDomain F y R (translateRunPhase R (q-p) phase) (q-p+owner)))
    (ownerIncidenceCuts (localWitnessBoxes F y R (translateRunPhase R (q-p) phase) reach (q-p+owner)) R
      (translateRunPhase R (q-p) phase)) (translateRunIndexCarry R (q-p) phase + u)
  have hlabel' : label' ∈ ownerRepresentativeLabels F y R (translateRunPhase R (q-p) phase) reach margin
      (actualOwnerIndexDomain F y R (translateRunPhase R (q-p) phase) (q-p+owner))
      (ownerIncidenceCuts (localWitnessBoxes F y R (translateRunPhase R (q-p) phase) reach (q-p+owner)) R
        (translateRunPhase R (q-p) phase)) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨huI', huLower'⟩, rfl⟩
  refine ⟨⟨label', hlabel'⟩, ?_⟩
  rw [← hulabel]
  exact ownerJointRankCode_transport_of_normalized_code F he R phase margin owner hmesh howner hL u











def actualRunCandidateCodes {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (R : Box d) (reach margin : ℕ) (x : FreeBinaryShift d) (owner : Site d) : Finset ℕ :=
  if (F.boxAt x owner).lower = owner then selectedAllPhaseRunCodes F x R reach margin owner (fun _ => True) else ∅













theorem actualRunCandidateCodes_subset {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ) (x : FreeBinaryShift d) (p : Site d) :
    actualRunCandidateCodes F R reach margin x p ⊆ selectedAllPhaseRunCodes F x R reach margin p (fun _ => True) := by
  unfold actualRunCandidateCodes
  split_ifs <;> simp

def actualRunCandidateCodeEmbedding {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ) (x : FreeBinaryShift d) (p : Site d) :
    ↥(actualRunCandidateCodes F R reach margin x p) ↪ AllPhaseIncomingRunLabel F x R reach margin p where
  toFun c := selectedAllPhaseRunCodeEmbedding F x R reach margin p (fun _ => True)
    ⟨c.val, actualRunCandidateCodes_subset F R margin x p c.property⟩
  inj' := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun c : ↥(selectedAllPhaseRunCodes F x R reach margin p (fun _ => True)) => c.val)
      ((selectedAllPhaseRunCodeEmbedding F x R reach margin p (fun _ => True)).injective he)

theorem actualRunCandidateCodeEmbedding_code {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ) (x : FreeBinaryShift d) (p : Site d)
    (code : ↥(actualRunCandidateCodes F R reach margin x p)) :
    allPhaseIncomingRunCode F x R reach margin p (actualRunCandidateCodeEmbedding F R margin x p code) = code.val :=
  (Finset.mem_image.mp (actualRunCandidateCodes_subset F R margin x p code.property)).choose_spec.2





end ContinuousRectangleTilings


