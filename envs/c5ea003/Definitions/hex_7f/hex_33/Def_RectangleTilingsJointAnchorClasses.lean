-- Prove2me | Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
-- name    : RectangleTilingsJointAnchorClasses
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:59.111484+00:00
-- url     : https://prove2.me/theorems/7f3371e7-d176-5676-bd7c-5468cccc054c
-- title:
--   RectangleTilingsJointAnchorClasses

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
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Joint fibers of actual representative anchors

The domain is a literal finite half-open box of grid indices. Joint mark
and incidence labels have rectangular fibers. Only lower-corner indices
of completed classes are retained, so each actual carrier is counted once.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

abbrev EndpointProfile {d : ℕ} (cuts : Fin d → Finset ℤ) :=
  (i : Fin d) → Fin ((cuts i).card + 1)

abbrev JointAnchorLabel {d : ℕ} (markCuts incidenceCuts : Fin d → Finset ℤ) :=
  EndpointProfile markCuts × EndpointProfile incidenceCuts

def jointAnchorLabel {d : ℕ} (markCuts incidenceCuts : Fin d → Finset ℤ) (u : Site d) :
    JointAnchorLabel markCuts incidenceCuts :=
  (anchorIntervalProfile markCuts u, anchorIntervalProfile incidenceCuts u)

def jointAnchorFiber {d : ℕ} (I : HalfOpenLatticeBox d) (markCuts incidenceCuts : Fin d → Finset ℤ)
    (q : JointAnchorLabel markCuts incidenceCuts) : Finset (Site d) := by
  classical
  exact (runGeometryCells I).filter (fun u => jointAnchorLabel markCuts incidenceCuts u = q)

def indexFiberHull {d : ℕ} (S : Finset (Site d)) (hS : S.Nonempty) : HalfOpenLatticeBox d :=
  ⟨fun i => (S.image (fun u => u i)).min' (hS.image _),
   fun i => (S.image (fun u => u i)).max' (hS.image _) + 1⟩

theorem indexFiberHull_contains {d : ℕ} {S : Finset (Site d)} (hS : S.Nonempty)
    {u : Site d} (hu : u ∈ S) : u ∈ (indexFiberHull S hS).cells := by
  intro i
  have hm := (S.image (fun v => v i)).min'_le (u i) (Finset.mem_image_of_mem _ hu)
  have hM := (S.image (fun v => v i)).le_max' (u i) (Finset.mem_image_of_mem _ hu)
  exact ⟨hm, by change u i < (S.image (fun v => v i)).max' _ + 1; omega⟩

theorem indexFiberHull_coordinate_brackets {d : ℕ} {S : Finset (Site d)} (hS : S.Nonempty)
    {u : Site d} (hu : u ∈ (indexFiberHull S hS).cells) (i : Fin d) :
    ∃ a ∈ S, ∃ b ∈ S, a i ≤ u i ∧ u i ≤ b i := by
  obtain ⟨a, ha, heqa⟩ := Finset.mem_image.mp ((S.image (fun v => v i)).min'_mem (hS.image _))
  obtain ⟨b, hb, heqb⟩ := Finset.mem_image.mp ((S.image (fun v => v i)).max'_mem (hS.image _))
  have hi := hu i
  change (S.image (fun v => v i)).min' (hS.image _) ≤ u i ∧
    u i < (S.image (fun v => v i)).max' (hS.image _) + 1 at hi
  exact ⟨a, ha, b, hb, by omega, by omega⟩

/-- Joint endpoint fibers inside a real rectangular index domain are
themselves literal finite rectangles. -/
theorem jointAnchorFiber_eq_hull {d : ℕ} (I : HalfOpenLatticeBox d)
    (markCuts incidenceCuts : Fin d → Finset ℤ) (q : JointAnchorLabel markCuts incidenceCuts)
    (hS : (jointAnchorFiber I markCuts incidenceCuts q).Nonempty) :
    jointAnchorFiber I markCuts incidenceCuts q =
      runGeometryCells (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS) := by
  classical
  ext u
  rw [mem_runGeometryCells]
  constructor
  · exact indexFiberHull_contains hS
  · intro hu
    have hbrackets := indexFiberHull_coordinate_brackets hS hu
    have hI : u ∈ I.cells := by
      intro i
      obtain ⟨a, ha, b, hb, hai, hub⟩ := hbrackets i
      have haI := (mem_runGeometryCells I a).mp (Finset.mem_filter.mp ha).1
      have hbI := (mem_runGeometryCells I b).mp (Finset.mem_filter.mp hb).1
      have hia := haI i
      have hib := hbI i
      constructor <;> omega
    apply Finset.mem_filter.mpr
    refine ⟨(mem_runGeometryCells I u).mpr hI, ?_⟩
    apply Prod.ext
    · funext i
      apply Fin.ext
      obtain ⟨a, ha, b, hb, hai, hub⟩ := hbrackets i
      have hqa := congrArg (fun p => (p.1 i).val) (Finset.mem_filter.mp ha).2
      have hqb := congrArg (fun p => (p.1 i).val) (Finset.mem_filter.mp hb).2
      have hlo := anchorIntervalRank_mono (markCuts i) hai
      have hhi := anchorIntervalRank_mono (markCuts i) hub
      change anchorIntervalRank (markCuts i) (u i) = (q.1 i).val
      change anchorIntervalRank (markCuts i) (a i) = (q.1 i).val at hqa
      change anchorIntervalRank (markCuts i) (b i) = (q.1 i).val at hqb
      omega
    · funext i
      apply Fin.ext
      obtain ⟨a, ha, b, hb, hai, hub⟩ := hbrackets i
      have hqa := congrArg (fun p => (p.2 i).val) (Finset.mem_filter.mp ha).2
      have hqb := congrArg (fun p => (p.2 i).val) (Finset.mem_filter.mp hb).2
      have hlo := anchorIntervalRank_mono (incidenceCuts i) hai
      have hhi := anchorIntervalRank_mono (incidenceCuts i) hub
      change anchorIntervalRank (incidenceCuts i) (u i) = (q.2 i).val
      change anchorIntervalRank (incidenceCuts i) (a i) = (q.2 i).val at hqa
      change anchorIntervalRank (incidenceCuts i) (b i) = (q.2 i).val at hqb
      omega

def MergedLowerCorner {d : ℕ} (mark : Site d → Fin d → Prop) (u : Site d) : Prop :=
  ∀ w, MacroMergeEquivalent mark u w → ∀ i, u i ≤ w i



theorem mergedLowerCorner_iff_relative_lower_zero {d : ℕ} {mark : Site d → Fin d → Prop}
    (u : Site d) (B : MacroIndexBlock d)
    (hclass : ∀ w, (macroIndexBlockTranslate u B).Contains w ↔ MacroMergeEquivalent mark u w) :
    MergedLowerCorner mark u ↔ B.lower = 0 := by
  have hzero : B.Contains 0 := by
    have h := (hclass u).mpr (MacroMergeEquivalent.refl _ _)
    simpa only [sub_self] using (macroIndexBlock_contains_translate_iff u B u).mp h
  constructor
  · intro hu
    funext i
    have hlo : B.Contains B.lower := fun j => ⟨le_rfl, (hzero j).1.trans (hzero j).2⟩
    have hrel := (hclass (u + B.lower)).mp (macroIndexBlock_contains_translate u hlo)
    have hmin := hu _ hrel i
    have hle := (hzero i).1
    change B.lower i ≤ 0 at hle
    change u i ≤ u i + B.lower i at hmin
    change B.lower i = 0
    omega
  · intro hlow w hw i
    have hi := ((hclass w).mpr hw i).1
    change u i + B.lower i ≤ w i at hi
    rw [hlow] at hi
    simpa only [Pi.zero_apply, add_zero] using hi

theorem mergedLowerCorner_profile_invariant {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u v : Site d)
    (hprofile : ∀ delta ∈ latticeCube d 1, ∀ i, mark (u + delta) i ↔ mark (v + delta) i) :
    MergedLowerCorner mark u ↔ MergedLowerCorner mark v := by
  obtain ⟨B, _, _, _, hu, hv⟩ := exists_common_translated_macro_block hexcl u v hprofile
  exact (mergedLowerCorner_iff_relative_lower_zero u B hu).trans
    (mergedLowerCorner_iff_relative_lower_zero v B hv).symm

def ownerProfileOrigins {d : ℕ} (I : HalfOpenLatticeBox d) : Finset (Site d) := by
  classical
  exact (runGeometryCells I).biUnion (fun u => (latticeCube d 1).image (fun delta => u + delta))

theorem mem_ownerProfileOrigins {d : ℕ} (I : HalfOpenLatticeBox d) {u delta : Site d}
    (hu : u ∈ runGeometryCells I) (hd : delta ∈ latticeCube d 1) : u + delta ∈ ownerProfileOrigins I := by
  classical
  exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨delta, hd, rfl⟩⟩

def ownerMarkCuts {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (I : HalfOpenLatticeBox d) : Fin d → Finset ℤ :=
  shiftedWindowCuts (actualMarkIndexWindows
    (actualWitnessChart (F.boxAt x) R phase reach (ownerProfileOrigins I)) R phase reach margin)

def ownerIncidenceCuts {d : ℕ} (chart : Finset (HalfOpenLatticeBox d))
    (R : Box d) (phase : Offset R) (i : Fin d) : Finset ℤ :=
  chart.biUnion (fun D => carrierEndpointCuts (offsetVector phase i) (R i : ℤ) (D.lower i) (D.upper i))

theorem owner_joint_labels_mark_congr {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (incidenceCuts : Fin d → Finset ℤ) {u v : Site d}
    (hu : u ∈ runGeometryCells I) (hv : v ∈ runGeometryCells I)
    (heq : jointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts u =
      jointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts v) :
    ∀ delta ∈ latticeCube d 1, ∀ i,
      MacroGridFaceMarked (F.boxAt x) R phase reach margin (u + delta) i ↔
        MacroGridFaceMarked (F.boxAt x) R phase reach margin (v + delta) i := by
  apply actualMarkProfile_congr_on_origins (F.boxAt x)
    (fun _ _ hw => F.boxAt_agrees_on_box x hw) ?_ R phase reach margin (ownerProfileOrigins I) u v
    (congrArg Prod.fst heq) (fun delta hd => mem_ownerProfileOrigins I hu hd)
    (fun delta hd => mem_ownerProfileOrigins I hv hd)
  intro s i
  have hw := (F.boxAt_width x s i).1
  have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
  omega

def ownerRepresentatives {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (I : HalfOpenLatticeBox d) : Finset (Site d) := by
  classical
  exact (runGeometryCells I).filter (MergedLowerCorner (MacroGridFaceMarked (F.boxAt x) R phase reach margin))

def ownerRepresentativeLabels {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (I : HalfOpenLatticeBox d) (incidenceCuts : Fin d → Finset ℤ) :
    Finset (JointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts) := by
  classical
  exact (ownerRepresentatives F x R phase reach margin I).image
    (jointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts)

theorem ownerRepresentative_fiber_subset {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (incidenceCuts : Fin d → Finset ℤ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    {q : JointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts}
    (hq : q ∈ ownerRepresentativeLabels F x R phase reach margin I incidenceCuts) :
    jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q ⊆
      ownerRepresentatives F x R phase reach margin I := by
  classical
  obtain ⟨v, hv, hvq⟩ := Finset.mem_image.mp hq
  obtain ⟨hvI, hvLower⟩ := Finset.mem_filter.mp hv
  intro u hu
  obtain ⟨huI, huq⟩ := Finset.mem_filter.mp hu
  apply Finset.mem_filter.mpr
  refine ⟨huI, ?_⟩
  exact (mergedLowerCorner_profile_invariant hexcl v u
    (owner_joint_labels_mark_congr F x R phase reach margin I incidenceCuts hvI huI
      (hvq.trans huq.symm))).mp hvLower

theorem ownerRepresentative_fiber_nonempty {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (incidenceCuts : Fin d → Finset ℤ)
    {q : JointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts}
    (hq : q ∈ ownerRepresentativeLabels F x R phase reach margin I incidenceCuts) :
    (jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q).Nonempty := by
  classical
  obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp hq
  exact ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, huq⟩⟩





theorem indexFiberHull_width_pos {d : ℕ} (S : Finset (Site d)) (hS : S.Nonempty) (i : Fin d) :
    (indexFiberHull S hS).lower i < (indexFiberHull S hS).upper i := by
  have h := (S.image (fun u => u i)).min'_le_max' (hS.image _)
  change (S.image (fun u => u i)).min' (hS.image _) < (S.image (fun u => u i)).max' (hS.image _) + 1
  omega

def indexFiberCount {d : ℕ} (S : Finset (Site d)) (hS : S.Nonempty) : Box d :=
  fun i => ⟨((indexFiberHull S hS).upper i - (indexFiberHull S hS).lower i).toNat,
    by have hp := indexFiberHull_width_pos S hS i; omega⟩

theorem jointAnchorFiber_parametrization {d : ℕ} (I : HalfOpenLatticeBox d)
    (markCuts incidenceCuts : Fin d → Finset ℤ) (q : JointAnchorLabel markCuts incidenceCuts)
    (hS : (jointAnchorFiber I markCuts incidenceCuts q).Nonempty) :
    jointAnchorFiber I markCuts incidenceCuts q =
      runOffsetCells (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower
        (fun i => (indexFiberCount (jointAnchorFiber I markCuts incidenceCuts q) hS i : ℕ)) := by
  have hbox := runGeometryBox_sideLengths
    (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS)
    (fun i => (indexFiberHull_width_pos _ hS i).le)
  calc
    _ = runGeometryCells (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS) :=
      jointAnchorFiber_eq_hull I markCuts incidenceCuts q hS
    _ = runGeometryCells (runGeometryBox
        (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower
        (runSideLengths (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS))) :=
      congrArg runGeometryCells hbox
    _ = _ := runGeometryCells_eq_offsetCells _ _

theorem jointAnchorFiber_lower_mem {d : ℕ} (I : HalfOpenLatticeBox d)
    (markCuts incidenceCuts : Fin d → Finset ℤ) (q : JointAnchorLabel markCuts incidenceCuts)
    (hS : (jointAnchorFiber I markCuts incidenceCuts q).Nonempty) :
    (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower ∈
      jointAnchorFiber I markCuts incidenceCuts q := by
  have hmem := (mem_runGeometryCells _ _).mpr (fun i =>
    ⟨le_rfl, indexFiberHull_width_pos (jointAnchorFiber I markCuts incidenceCuts q) hS i⟩)
  exact Eq.mpr (congrArg (fun T : Finset (Site d) =>
    (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower ∈ T)
    (jointAnchorFiber_eq_hull I markCuts incidenceCuts q hS)) hmem

theorem jointAnchorFiber_offset_mem {d : ℕ} (I : HalfOpenLatticeBox d)
    (markCuts incidenceCuts : Fin d → Finset ℤ) (q : JointAnchorLabel markCuts incidenceCuts)
    (hS : (jointAnchorFiber I markCuts incidenceCuts q).Nonempty)
    (t : Offset (indexFiberCount (jointAnchorFiber I markCuts incidenceCuts q) hS)) :
    (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower + offsetVector t ∈
      jointAnchorFiber I markCuts incidenceCuts q := by
  classical
  have hmem : (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower + offsetVector t ∈
      runOffsetCells (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower
        (fun i => (indexFiberCount (jointAnchorFiber I markCuts incidenceCuts q) hS i : ℕ)) :=
    Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
  exact Eq.mpr (congrArg (fun T : Finset (Site d) =>
    (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower + offsetVector t ∈ T)
    (jointAnchorFiber_parametrization I markCuts incidenceCuts q hS)) hmem

private theorem translated_relative_class {d : ℕ} {mark : Site d → Fin d → Prop}
    (a : Site d) (B : MacroIndexBlock d)
    (hclass : ∀ z, B.Contains z ↔ MacroMergeEquivalent (pullbackMark a mark) 0 z) :
    ∀ w, (macroIndexBlockTranslate a B).Contains w ↔ MacroMergeEquivalent mark a w := by
  intro w
  rw [macroIndexBlock_contains_translate_iff]
  have heq : a + (w - a) = w := by abel
  simpa only [add_zero, heq] using (hclass (w - a)).trans
    (macroMergeEquivalent_pullback_iff a mark 0 (w - a))

/-- A selected real joint fiber has one common relative completed shape,
whose lower corner is zero. Every index in the fiber is a representative. -/
theorem owner_fiber_common_shape {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (incidenceCuts : Fin d → Finset ℤ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    {q : JointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts}
    (hq : q ∈ ownerRepresentativeLabels F x R phase reach margin I incidenceCuts) :
    ∃ B : MacroIndexBlock d, B.WidthAtMost 1 ∧ B.lower = 0 ∧
      ∀ u ∈ jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q,
        MacroMergeCluster (MacroGridFaceMarked (F.boxAt x) R phase reach margin) (macroIndexBlockTranslate u B) ∧
        ∀ w, (macroIndexBlockTranslate u B).Contains w ↔
          MacroMergeEquivalent (MacroGridFaceMarked (F.boxAt x) R phase reach margin) u w := by
  classical
  let mark := MacroGridFaceMarked (F.boxAt x) R phase reach margin
  have hS := ownerRepresentative_fiber_nonempty F x R phase reach margin I incidenceCuts hq
  let S := jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q
  let p := (indexFiberHull S hS).lower
  have hp : p ∈ S := jointAnchorFiber_lower_mem I _ incidenceCuts q hS
  have hpRep := ownerRepresentative_fiber_subset F x R phase reach margin I incidenceCuts hexcl hq hp
  obtain ⟨B, hB, hwidth, hclass⟩ := macroMergeClass_is_finite_block (hexcl.pullback p) 0
  have hpClass := translated_relative_class p B hclass
  have hlow : B.lower = 0 := (mergedLowerCorner_iff_relative_lower_zero p B hpClass).mp
    (Finset.mem_filter.mp hpRep).2
  have hzero : B.Contains 0 := (hclass 0).mpr (MacroMergeEquivalent.refl _ _)
  refine ⟨B, hwidth, hlow, ?_⟩
  intro u hu
  have hprofiles := owner_joint_labels_mark_congr F x R phase reach margin I incidenceCuts
    (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hu).1
    ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hu).2.symm)
  have hlocal : ∀ delta, MacroMergeEquivalent (pullbackMark p mark) 0 delta ↔
      MacroMergeEquivalent (pullbackMark u mark) 0 delta := by
    intro delta
    apply macroMergeEquivalent_iff_of_local_marks (hexcl.pullback p) (hexcl.pullback u) 0 ?_ delta
    intro w hw i
    have hd : w ∈ latticeCube d 1 := by
      simpa only [sub_zero] using (coordinateDistLE_iff_sub_mem_cube w 0).mp hw.symm
    exact hprofiles w hd i
  have hBu : MacroMergeCluster (pullbackMark u mark) B := by
    apply hB.transport
    intro w hw i hm
    have hd : w ∈ latticeCube d 1 := by
      have hdist := MacroIndexBlock.distance_of_width hwidth hw hzero
      simpa only [sub_zero] using (coordinateDistLE_iff_sub_mem_cube w 0).mp hdist
    exact (hprofiles w hd i).mp hm
  exact ⟨hBu.translate_pullback, translated_relative_class u B (fun z => (hclass z).trans (hlocal z))⟩

theorem jointAnchorFiber_neighbor_mem {d : ℕ} (I : HalfOpenLatticeBox d)
    (markCuts incidenceCuts : Fin d → Finset ℤ) (q : JointAnchorLabel markCuts incidenceCuts)
    (hS : (jointAnchorFiber I markCuts incidenceCuts q).Nonempty) (i : Fin d)
    (hcount : 1 < (indexFiberCount (jointAnchorFiber I markCuts incidenceCuts q) hS i : ℕ)) :
    (indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS).lower + Pi.single i (1 : ℤ) ∈
      jointAnchorFiber I markCuts incidenceCuts q := by
  let H := indexFiberHull (jointAnchorFiber I markCuts incidenceCuts q) hS
  have hmem : H.lower + Pi.single i (1 : ℤ) ∈ runGeometryCells H := by
    apply (mem_runGeometryCells _ _).mpr
    intro j
    by_cases hji : j = i
    · subst j
      have hp := indexFiberHull_width_pos (jointAnchorFiber I markCuts incidenceCuts q) hS i
      change 1 < (H.upper i - H.lower i).toNat at hcount
      simp only [Pi.add_apply, Pi.single_eq_same]
      change H.lower i ≤ H.lower i + 1 ∧ H.lower i + 1 < H.upper i
      constructor <;> omega
    · have hp := indexFiberHull_width_pos (jointAnchorFiber I markCuts incidenceCuts q) hS j
      simpa only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero] using
        (show H.lower j ≤ H.lower j ∧ H.lower j < H.upper j from ⟨le_rfl, hp⟩)
  exact Eq.mpr (congrArg (fun T : Finset (Site d) => H.lower + Pi.single i (1 : ℤ) ∈ T)
    (jointAnchorFiber_eq_hull I markCuts incidenceCuts q hS)) hmem

theorem owner_fiber_variable_shape_zero {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (incidenceCuts : Fin d → Finset ℤ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (q : JointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts)
    (hS : (jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q).Nonempty)
    (B : MacroIndexBlock d) (hlow : B.lower = 0)
    (hshape : ∀ u ∈ jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q,
      MacroMergeCluster (MacroGridFaceMarked (F.boxAt x) R phase reach margin) (macroIndexBlockTranslate u B) ∧
      ∀ w, (macroIndexBlockTranslate u B).Contains w ↔
        MacroMergeEquivalent (MacroGridFaceMarked (F.boxAt x) R phase reach margin) u w)
    (i : Fin d)
    (hcount : 1 < (indexFiberCount (jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q) hS i : ℕ)) :
    B.upper i = 0 := by
  classical
  let p := (indexFiberHull (jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q) hS).lower
  have hp := jointAnchorFiber_lower_mem I _ incidenceCuts q hS
  have hnext := jointAnchorFiber_neighbor_mem I _ incidenceCuts q hS i hcount
  have hprofiles := owner_joint_labels_mark_congr F x R phase reach margin I incidenceCuts
    (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hnext).1
    ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hnext).2.symm)
  have hcenter := ((hshape p hp).2 p).mpr (MacroMergeEquivalent.refl _ _)
  have heq := (hshape p hp).1.axis_width_zero_of_shifted_profile_agreement i hexcl hcenter
    (fun delta hd => hprofiles delta hd i)
  change p i + B.upper i = p i + B.lower i at heq
  rw [hlow] at heq
  simpa only [Pi.zero_apply, add_zero] using (add_left_cancel heq : B.upper i = (0 : Site d) i)

def fiberAlignedClass {d : ℕ} (R : Box d) (phase : Offset R) (S : Finset (Site d)) (hS : S.Nonempty)
    (B : MacroIndexBlock d) (hupper : ∀ i, 0 ≤ B.upper i)
    (hvariable : ∀ i, 1 < (indexFiberCount S hS i : ℕ) → B.upper i = 0) : AlignedAnchorClass d where
  origin := periodicGridAnchor R phase (indexFiberHull S hS).lower
  step := R
  count := indexFiberCount S hS
  fringe := fun i => ⟨(B.upper i + 1).toNat * (R i : ℕ),
    Nat.mul_pos (by have hi := hupper i; omega) (R i).property⟩
  stationary_or_full i := by
    by_cases hone : (indexFiberCount S hS i : ℕ) = 1
    · exact Or.inl hone
    · have hcount : 1 < (indexFiberCount S hS i : ℕ) := by
        have hp : 0 < (indexFiberCount S hS i : ℕ) := (indexFiberCount S hS i).property
        omega
      apply Or.inr
      apply Subtype.ext
      change (B.upper i + 1).toNat * (R i : ℕ) = (R i : ℕ)
      rw [hvariable i hcount]
      simp

theorem fiberAlignedClass_copyBox {d : ℕ} (R : Box d) (phase : Offset R)
    (S : Finset (Site d)) (hS : S.Nonempty) (B : MacroIndexBlock d)
    (hupper : ∀ i, 0 ≤ B.upper i)
    (hvariable : ∀ i, 1 < (indexFiberCount S hS i : ℕ) → B.upper i = 0)
    (hlow : B.lower = 0) (t : Offset (indexFiberCount S hS)) :
    ((fiberAlignedClass R phase S hS B hupper hvariable).copyBox t) =
      macroCarrierBox R phase (macroIndexBlockTranslate ((indexFiberHull S hS).lower + offsetVector t) B) := by
  apply HalfOpenLatticeBox.ext
  · funext i
    change (offsetVector phase i + (indexFiberHull S hS).lower i * (R i : ℤ)) +
      ((t i).val : ℤ) * (R i : ℤ) =
      offsetVector phase i + (((indexFiberHull S hS).lower i + ((t i).val : ℤ)) + B.lower i) * (R i : ℤ)
    rw [hlow]
    simp only [Pi.zero_apply, add_zero]
    ring
  · funext i
    have hfactor : (((B.upper i + 1).toNat : ℕ) : ℤ) = B.upper i + 1 :=
      Int.toNat_of_nonneg (by have hi := hupper i; omega)
    change (offsetVector phase i + (indexFiberHull S hS).lower i * (R i : ℤ)) +
      ((t i).val : ℤ) * (R i : ℤ) + (((B.upper i + 1).toNat * (R i : ℕ) : ℕ) : ℤ) =
      offsetVector phase i + (((indexFiberHull S hS).lower i + ((t i).val : ℤ) + B.upper i) + 1) * (R i : ℤ)
    rw [Nat.cast_mul, hfactor]
    ring

theorem carrierEndpointCuts_mem_rebase (phase mesh lo hi p k : ℤ) (hm : 0 < mesh) :
    k ∈ carrierEndpointCuts (phase + p * mesh) mesh lo hi ↔
      k + p ∈ carrierEndpointCuts phase mesh lo hi := by
  have he (a : ℤ) : (a - (phase + p * mesh)) / mesh = (a - phase) / mesh - p := by
    have hd : mesh ∣ p * mesh := ⟨p, mul_comm _ _⟩
    rw [show a - (phase + p * mesh) = a - phase - p * mesh by omega,
      Int.sub_ediv_of_dvd (a - phase) hd, Int.mul_ediv_cancel p hm.ne']
  simp only [carrierEndpointCuts, he, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem anchorIntervalRank_rebase (old new : Finset ℤ) (p n : ℤ)
    (hshift : ∀ k, k ∈ new ↔ k + p ∈ old) :
    anchorIntervalRank new n = anchorIntervalRank old (n + p) := by
  have h : (new.filter (fun k => k ≤ n)).image (fun k => k + p) = old.filter (fun k => k ≤ n + p) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hun⟩, rfl⟩
      exact ⟨(hshift u).mp hu, by omega⟩
    · rintro ⟨hk, hkn⟩
      have he : k - p + p = k := by omega
      refine ⟨k - p, ⟨(hshift _).mpr (he.symm ▸ hk), by omega⟩, he⟩
  have hI : Function.Injective (fun k : ℤ => k + p) := by intro a b hab; exact add_right_cancel hab
  unfold anchorIntervalRank
  rw [← h, Finset.card_image_of_injective _ hI]

theorem aligned_refines_ownerIncidence {d : ℕ} (C : AlignedAnchorClass d)
    (R : Box d) (phase : Offset R) (p : Site d) (chart : Finset (HalfOpenLatticeBox d))
    (horigin : C.origin = periodicGridAnchor R phase p) (hstep : C.step = R)
    (hlabels : ∀ t : Offset C.count,
      anchorIntervalProfile (ownerIncidenceCuts chart R phase) (p + C.indexVector t) =
        anchorIntervalProfile (ownerIncidenceCuts chart R phase) p) :
    C.RefinesChartIncidence chart := by
  have hshift (i : Fin d) (k : ℤ) : k ∈ C.chartIncidenceCuts chart i ↔
      k + p i ∈ ownerIncidenceCuts chart R phase i := by
    simp only [AlignedAnchorClass.chartIncidenceCuts, ownerIncidenceCuts, Finset.mem_biUnion]
    constructor
    · rintro ⟨D, hD, hk⟩
      refine ⟨D, hD, (carrierEndpointCuts_mem_rebase (offsetVector phase i) (R i : ℤ)
        (D.lower i) (D.upper i) (p i) k (by exact_mod_cast (R i).property)).mp ?_⟩
      change k ∈ carrierEndpointCuts (C.origin i) (C.step i : ℤ) (D.lower i) (D.upper i) at hk
      simpa only [horigin, hstep, periodicGridAnchor] using hk
    · rintro ⟨D, hD, hk⟩
      refine ⟨D, hD, ?_⟩
      have h := (carrierEndpointCuts_mem_rebase (offsetVector phase i) (R i : ℤ)
        (D.lower i) (D.upper i) (p i) k (by exact_mod_cast (R i).property)).mpr hk
      change k ∈ carrierEndpointCuts (C.origin i) (C.step i : ℤ) (D.lower i) (D.upper i)
      simpa only [horigin, hstep, periodicGridAnchor] using h
  intro t
  funext i
  apply Fin.ext
  change anchorIntervalRank (C.chartIncidenceCuts chart i) (C.indexVector t i) =
    anchorIntervalRank (C.chartIncidenceCuts chart i) 0
  rw [anchorIntervalRank_rebase _ _ (p i) (C.indexVector t i) (hshift i),
    anchorIntervalRank_rebase _ _ (p i) 0 (hshift i)]
  have h := congrArg Fin.val (congrFun (hlabels t) i)
  change anchorIntervalRank (ownerIncidenceCuts chart R phase i) (p i + C.indexVector t i) =
    anchorIntervalRank (ownerIncidenceCuts chart R phase i) (p i) at h
  simpa only [add_comm, add_zero] using h

structure ActualAlignedFiber {d : ℕ} (mark : Site d → Fin d → Prop) (R : Box d) (phase : Offset R)
    (S : Finset (Site d)) (chart : Finset (HalfOpenLatticeBox d)) where
  lower : Site d
  shape : MacroIndexBlock d
  family : AlignedAnchorClass d
  shape_width : shape.WidthAtMost 1
  shape_lower : shape.lower = 0
  origin_eq : family.origin = periodicGridAnchor R phase lower
  step_eq : family.step = R
  index_cells : S = runOffsetCells lower (fun i => (family.count i : ℕ))
  refinement : family.RefinesChartIncidence chart
  copy_box : ∀ t : Offset family.count, family.copyBox t =
    macroCarrierBox R phase (macroIndexBlockTranslate (lower + offsetVector t) shape)
  copy_cluster : ∀ t : Offset family.count,
    MacroMergeCluster mark (macroIndexBlockTranslate (lower + offsetVector t) shape)
  copy_class : ∀ (t : Offset family.count) (w : Site d),
    (macroIndexBlockTranslate (lower + offsetVector t) shape).Contains w ↔
      MacroMergeEquivalent mark (lower + offsetVector t) w

/-- Actual selected joint fibers, including all incidence slots, are
literal aligned families of completed carriers. -/
theorem owner_joint_fiber_aligned {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    {q : JointAnchorLabel (ownerMarkCuts F x R phase reach margin I) (ownerIncidenceCuts chart R phase)}
    (hq : q ∈ ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)) :
    Nonempty (ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase
      (jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) (ownerIncidenceCuts chart R phase) q) chart) := by
  classical
  let inc := ownerIncidenceCuts chart R phase
  let S := jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) inc q
  have hS := ownerRepresentative_fiber_nonempty F x R phase reach margin I inc hq
  let p := (indexFiberHull S hS).lower
  have hp : p ∈ S := jointAnchorFiber_lower_mem I _ inc q hS
  obtain ⟨B, hwidth, hlow, hshape⟩ := owner_fiber_common_shape F x R phase reach margin I inc hexcl hq
  have hzero : B.Contains 0 := by
    have h := ((hshape p hp).2 p).mpr (MacroMergeEquivalent.refl _ _)
    simpa only [sub_self] using (macroIndexBlock_contains_translate_iff p B p).mp h
  have hupper : ∀ i, 0 ≤ B.upper i := fun i => (hzero i).2
  have hvariable : ∀ i, 1 < (indexFiberCount S hS i : ℕ) → B.upper i = 0 := by
    intro i hi
    exact owner_fiber_variable_shape_zero F x R phase reach margin I inc hexcl q hS B hlow hshape i hi
  let C := fiberAlignedClass R phase S hS B hupper hvariable
  have hindices : S = runOffsetCells p (fun i => (C.count i : ℕ)) :=
    jointAnchorFiber_parametrization I _ inc q hS
  have hmem (t : Offset C.count) : p + offsetVector t ∈ S :=
    jointAnchorFiber_offset_mem I _ inc q hS t
  have hrefine : C.RefinesChartIncidence chart := by
    apply aligned_refines_ownerIncidence C R phase p chart rfl rfl
    intro t
    exact congrArg Prod.snd ((Finset.mem_filter.mp (hmem t)).2.trans (Finset.mem_filter.mp hp).2.symm)
  exact ⟨{
    lower := p
    shape := B
    family := C
    shape_width := hwidth
    shape_lower := hlow
    origin_eq := rfl
    step_eq := rfl
    index_cells := hindices
    refinement := hrefine
    copy_box := fiberAlignedClass_copyBox R phase S hS B hupper hvariable hlow
    copy_cluster := fun t => (hshape _ (hmem t)).1
    copy_class := fun t => (hshape _ (hmem t)).2 }⟩



def representativeCarrierPiece {d : ℕ} (mark : Site d → Fin d → Prop) (R : Box d) (phase : Offset R)
    (region : Finset (Site d)) (u : Site d) : Finset (Site d) := by
  classical
  exact region.filter (fun z => MacroMergeEquivalent mark u (periodicGridEquiv R phase z).1)





def ownerJointCatalogue {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (I : HalfOpenLatticeBox d) (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (q : ↥(ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase))) :
    ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase
      (jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) (ownerIncidenceCuts chart R phase) q.val) chart :=
  Classical.choice (owner_joint_fiber_aligned F x R phase reach margin I chart hexcl q.property)



def actualOwnerIndexDomain {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (owner : Site d) : HalfOpenLatticeBox d :=
  gridIndexWindow R phase (F.boxAt x owner)

theorem mem_actualOwnerIndexDomain {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (owner u : Site d) :
    u ∈ runGeometryCells (actualOwnerIndexDomain F x R phase owner) ↔
      periodicGridAnchor R phase u ∈ (F.boxAt x owner).cells := by
  rw [mem_runGeometryCells]
  exact mem_gridIndexWindow_iff R phase (F.boxAt x owner) u

theorem actual_owner_profile_origins_near {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) :
    ∀ u ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner),
      CoordinateDistLE (4 * F.scale) (periodicGridAnchor R phase u) owner := by
  classical
  intro u hu
  obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp huv
  have hvBox := (mem_actualOwnerIndexDomain F x R phase owner v).mp hv
  have hvNear : CoordinateDistLE (3 * F.scale) (periodicGridAnchor R phase v) owner := by
    intro i
    have hvi := hvBox i
    have hoi := F.boxAt_contains x owner i
    have hwidth := (F.boxAt_width x owner i).2
    rw [abs_le]
    change -(3 * (F.scale : ℤ)) ≤ periodicGridAnchor R phase v i - owner i ∧
      periodicGridAnchor R phase v i - owner i ≤ 3 * (F.scale : ℤ)
    constructor <;> omega
  have hindex : CoordinateDistLE 1 (v + delta) v := by
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i
  have hshift := periodicGridAnchor_distance R phase hmesh hindex
  simpa only [Nat.one_mul, show F.scale + 3 * F.scale = 4 * F.scale by omega] using hshift.triangle hvNear



theorem ActualAlignedFiber.index_mem {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (t : Offset T.family.count) :
    T.lower + offsetVector t ∈ S := by
  classical
  have hmem : T.lower + offsetVector t ∈ runOffsetCells T.lower (fun i => (T.family.count i : ℕ)) :=
    Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
  exact Eq.mpr (congrArg (fun U : Finset (Site d) => T.lower + offsetVector t ∈ U) T.index_cells) hmem



/-- Reach at least two macro meshes includes every actual coarse slot met
by a catalogue carrier. Thus the selected real witness chart loses no
component of its complete incidence vector. -/
theorem ownerJointCatalogue_support_in_witness_chart {d nearFactor gap M : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ M) (hreach : 2 * M ≤ reach)
    (q : ↥(ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)))
    (t : Offset (ownerJointCatalogue F x R phase reach margin I chart hexcl q).family.count)
    {z : Site d} (hz : z ∈ ((ownerJointCatalogue F x R phase reach margin I chart hexcl q).family.copyBox t).cells) :
    F.boxAt x z ∈ actualWitnessChart (F.boxAt x) R phase reach (ownerProfileOrigins I) := by
  classical
  let T := ownerJointCatalogue F x R phase reach margin I chart hexcl q
  let u := T.lower + offsetVector t
  have huS := T.index_mem t
  have huI : u ∈ runGeometryCells I := (Finset.mem_filter.mp huS).1
  have huOrigins : u ∈ ownerProfileOrigins I := by
    simpa only [add_zero] using mem_ownerProfileOrigins I huI (zero_mem_latticeCube d 1)
  have hwidth : (macroIndexBlockTranslate u T.shape).WidthAtMost 1 := by
    intro i
    have hi := T.shape_width i
    change u i + T.shape.upper i - (u i + T.shape.lower i) ≤ (1 : ℤ)
    omega
  have hlow : (macroIndexBlockTranslate u T.shape).lower = u := by
    change u + T.shape.lower = u
    rw [T.shape_lower, add_zero]
  have hzCarrier : z ∈ (macroCarrierBox R phase (macroIndexBlockTranslate u T.shape)).cells := by
    change z ∈ (T.family.copyBox t).cells at hz
    rw [T.copy_box t] at hz
    exact hz
  have hnear := macroCarrierBox_point_near_lower R phase hwidth hmesh hzCarrier
  rw [hlow] at hnear
  exact actualWitnessChart_complete (F.boxAt x) R phase reach (ownerProfileOrigins I) huOrigins
    (hnear.mono hreach)

end ContinuousRectangleTilings


