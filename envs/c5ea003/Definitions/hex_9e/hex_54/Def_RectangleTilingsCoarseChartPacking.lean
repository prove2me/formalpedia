-- Prove2me | Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
-- name    : RectangleTilingsCoarseChartPacking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:52:25.794603+00:00
-- url     : https://prove2.me/theorems/9e540743-0622-5b96-8757-4b7592d9e5f8
-- title:
--   RectangleTilingsCoarseChartPacking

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
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_2b.hex_80.Def_RectangleTilingsCoarseBoxes
import Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover
import Definitions.hex_17.hex_76.Def_RectangleTilingsRegulatedCover
import Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels

/-!
# Uniform packing of actual retained coarse boxes

No lower-width/scale comparison is assumed. Actual retained boxes inherit
their endpoint levels from nearby separated donor markers. Packing those
donors bounds the endpoint palette and hence the number of actual boxes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem card_boxes_le_endpoint_palette {d L : ℕ} (chart : Finset (HalfOpenLatticeBox d))
    (levels : Fin d → Finset ℤ)
    (hends : ∀ C ∈ chart, ∀ i, C.lower i ∈ levels i ∧ C.upper i ∈ levels i)
    (hcard : ∀ i, (levels i).card ≤ L) : chart.card ≤ (L * L) ^ d := by
  classical
  let encode : ↥chart → ((i : Fin d) → ↥(levels i) × ↥(levels i)) :=
    fun C i => (⟨C.val.lower i, (hends C.val C.property i).1⟩,
      ⟨C.val.upper i, (hends C.val C.property i).2⟩)
  have hinj : Function.Injective encode := by
    intro C D h
    apply Subtype.ext
    apply HalfOpenLatticeBox.ext
    · funext i
      exact congrArg (fun f => ((f i).1 : ℤ)) h
    · funext i
      exact congrArg (fun f => ((f i).2 : ℤ)) h
  have hbound := Fintype.card_le_of_injective encode hinj
  have hcount : chart.card ≤ ∏ i : Fin d, (levels i).card * (levels i).card := by
    simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_prod] using hbound
  refine hcount.trans ?_
  calc
    _ ≤ ∏ _i : Fin d, L * L := by
      apply Finset.prod_le_prod
      · intro i _
        exact Nat.zero_le _
      · intro i _
        exact Nat.mul_le_mul (hcard i) (hcard i)
    _ = _ := by simp

theorem RegulatedFaceFamily.boxAt_endpoint_donor
    {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (w : Site d) (i : Fin d) (a : ℤ)
    (ha : a = (F.boxAt x w).lower i ∨ a = (F.boxAt x w).upper i) :
    ∃ t ∈ (F.adjustment x).markers, CoordinateDistLE (5 * F.scale) t w ∧
      (a = ((F.adjustment x).box F.colors t).lower i ∨
        a = ((F.adjustment x).box F.colors t).upper i) := by
  let C := F.cover x
  have hret := (C.retainedBoxAt_spec w).1
  obtain ⟨t, ht, hnear, hlevel⟩ := C.retainedLevel_donor_near_site hret (F.boxAt_contains x w) ha
  change t ∈ (F.adjustment x).markers at ht
  change CoordinateDistLE (3 * (F.scale + F.room)) t w at hnear
  change a = ((F.adjustment x).box F.colors t).lower i ∨
    a = ((F.adjustment x).box F.colors t).upper i at hlevel
  have hdist : 3 * (F.scale + F.room) ≤ 5 * F.scale := by
    have hw := F.width_le
    omega
  exact ⟨t, ht, hnear.mono hdist, hlevel⟩

def regulatedDonorChart {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) : Finset (Site d) :=
  markerChart (F.adjustment x).markers ((A + 5) * F.scale) center

theorem regulatedDonorChart_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ) (center : Site d) :
    (regulatedDonorChart F x A center).card ≤ (2 * (A + 5) + 1) ^ d := by
  apply card_le_of_separated_in_cube (regulatedDonorChart F x A center) center
  · intro u hu v hv hne
    exact (F.ready x).separated u (mem_markerChart.mp hu).1 v (mem_markerChart.mp hv).1 hne
  · intro u hu
    exact (mem_markerChart.mp hu).2.mono
      (Nat.mul_le_mul_left (A + 5) (Nat.le_succ F.scale))

def regulatedDonorLevels {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) (i : Fin d) : Finset ℤ :=
  (regulatedDonorChart F x A center).biUnion (fun t =>
    { ((F.adjustment x).box F.colors t).lower i, ((F.adjustment x).box F.colors t).upper i })

theorem regulatedDonorLevels_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (i : Fin d) :
    (regulatedDonorLevels F x A center i).card ≤ 2 * (2 * (A + 5) + 1) ^ d := by
  have hlevels : (regulatedDonorLevels F x A center i).card ≤
      (regulatedDonorChart F x A center).card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro t _
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hdonors := regulatedDonorChart_card_le F x A center
  omega

/-- A count from the actual retained-box construction. The bound depends
on the locality factor A and dimension, not on gap, scale, or side lengths. -/
theorem RegulatedFaceFamily.nearby_actual_boxes_card_le
    {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) (chart : Finset (HalfOpenLatticeBox d))
    (hchart : ∀ C ∈ chart, ∃ w, F.boxAt x w = C ∧ CoordinateDistLE (A * F.scale) w center) :
    chart.card ≤ ((2 * (2 * (A + 5) + 1) ^ d) * (2 * (2 * (A + 5) + 1) ^ d)) ^ d := by
  apply card_boxes_le_endpoint_palette chart (regulatedDonorLevels F x A center) ?_
    (regulatedDonorLevels_card_le F x A center)
  intro C hC i
  obtain ⟨w, hw, hnear⟩ := hchart C hC
  have hendpoint (a : ℤ) (ha : a = C.lower i ∨ a = C.upper i) :
      a ∈ regulatedDonorLevels F x A center i := by
    obtain ⟨t, ht, htw, hlevel⟩ := F.boxAt_endpoint_donor x w i a (by simpa only [hw] using ha)
    have htc : CoordinateDistLE ((A + 5) * F.scale) t center :=
      (htw.triangle hnear).mono (by rw [Nat.add_mul]; omega)
    have htdonor : t ∈ regulatedDonorChart F x A center := mem_markerChart.mpr ⟨ht, htc⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨t, htdonor, ?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hlevel
  exact ⟨hendpoint _ (Or.inl rfl), hendpoint _ (Or.inr rfl)⟩

def actualCoarseChartBound (d A : ℕ) : ℕ :=
  ((2 * (2 * (A + 5) + 1) ^ d) * (2 * (2 * (A + 5) + 1) ^ d)) ^ d

theorem RegulatedFaceFamily.actualWitnessChart_near
    {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach A B : ℕ)
    (origins : Finset (Site d)) (center : Site d)
    (hanchors : ∀ u ∈ origins, CoordinateDistLE (A * F.scale) (periodicGridAnchor R phase u) center)
    (hreach : reach ≤ B * F.scale) :
    ∀ C ∈ actualWitnessChart (F.boxAt x) R phase reach origins,
      ∃ w, F.boxAt x w = C ∧ CoordinateDistLE ((A + B) * F.scale) w center := by
  classical
  intro C hC
  obtain ⟨w, hw, hwC⟩ := Finset.mem_image.mp hC
  obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwu
  have hnear : CoordinateDistLE reach (periodicGridAnchor R phase u + z) (periodicGridAnchor R phase u) := by
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube z).mp hz i
  refine ⟨_, hwC, ?_⟩
  exact ((hnear.mono hreach).triangle (hanchors u hu)).mono (by rw [Nat.add_mul]; omega)

/-- The witness chart used by actual mark classification is uniformly
bounded whenever its origins lie in a fixed scale-factor neighborhood. -/
theorem RegulatedFaceFamily.actualWitnessChart_card_le
    {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach A B : ℕ)
    (origins : Finset (Site d)) (center : Site d)
    (hanchors : ∀ u ∈ origins, CoordinateDistLE (A * F.scale) (periodicGridAnchor R phase u) center)
    (hreach : reach ≤ B * F.scale) :
    (actualWitnessChart (F.boxAt x) R phase reach origins).card ≤ actualCoarseChartBound d (A + B) := by
  exact F.nearby_actual_boxes_card_le x (A + B) center _
    (F.actualWitnessChart_near x R phase reach A B origins center hanchors hreach)



def macroIndexBlockTranslate {d : ℕ} (g : Site d) (B : MacroIndexBlock d) : MacroIndexBlock d :=
  ⟨g + B.lower, g + B.upper⟩

theorem macroIndexBlock_contains_translate {d : ℕ} (g : Site d) {B : MacroIndexBlock d}
    {u : Site d} (hu : B.Contains u) : (macroIndexBlockTranslate g B).Contains (g + u) := by
  intro i
  have hi := hu i
  change g i + B.lower i ≤ g i + u i ∧ g i + u i ≤ g i + B.upper i
  constructor <;> omega

theorem macroIndexBlock_contains_translate_iff {d : ℕ} (g : Site d) (B : MacroIndexBlock d)
    (w : Site d) : (macroIndexBlockTranslate g B).Contains w ↔ B.Contains (w - g) := by
  constructor <;> intro h i
  · have hi := h i
    change g i + B.lower i ≤ w i ∧ w i ≤ g i + B.upper i at hi
    change B.lower i ≤ w i - g i ∧ w i - g i ≤ B.upper i
    constructor <;> omega
  · have hi := h i
    change B.lower i ≤ w i - g i ∧ w i - g i ≤ B.upper i at hi
    change g i + B.lower i ≤ w i ∧ w i ≤ g i + B.upper i
    constructor <;> omega

private theorem macroIndexBlock_translate_hull {d : ℕ} (g : Site d) (B C : MacroIndexBlock d) :
    macroIndexBlockTranslate g (B.hull C) = (macroIndexBlockTranslate g B).hull (macroIndexBlockTranslate g C) := by
  apply congrArg₂ MacroIndexBlock.mk
  · funext i
    change g i + min (B.lower i) (C.lower i) = min (g i + B.lower i) (g i + C.lower i)
    omega
  · funext i
    change g i + max (B.upper i) (C.upper i) = max (g i + B.upper i) (g i + C.upper i)
    omega

private theorem macroIndexBlock_translate_edge {d : ℕ} (g u : Site d) (i : Fin d) :
    macroIndexBlockTranslate g (MacroIndexBlock.edge u i) = MacroIndexBlock.edge (g + u) i := by
  apply congrArg₂ MacroIndexBlock.mk
  · rfl
  · funext j
    by_cases hji : j = i
    · subst j; simp [MacroIndexBlock.edge, Pi.add_apply]; omega
    · simp [MacroIndexBlock.edge, Pi.add_apply, Function.update_of_ne hji]

theorem macroIndexBlock_translate_neg_cancel {d : ℕ} (g : Site d) (B : MacroIndexBlock d) :
    macroIndexBlockTranslate (-g) (macroIndexBlockTranslate g B) = B := by
  cases B
  simp [macroIndexBlockTranslate, ← add_assoc]

def pullbackMark {d : ℕ} (g : Site d) (mark : Site d → Fin d → Prop) : Site d → Fin d → Prop :=
  fun u i => mark (g + u) i

private theorem pullbackMark_neg_cancel {d : ℕ} (g : Site d) (mark : Site d → Fin d → Prop) :
    pullbackMark (-g) (pullbackMark g mark) = mark := by
  funext u i
  simp [pullbackMark, ← add_assoc]

theorem MacroMergeCluster.translate_pullback {d : ℕ} {g : Site d}
    {mark : Site d → Fin d → Prop} {B : MacroIndexBlock d}
    (hB : MacroMergeCluster (pullbackMark g mark) B) :
    MacroMergeCluster mark (macroIndexBlockTranslate g B) := by
  induction hB with
  | singleton u => exact .singleton (g + u)
  | edge u i hm =>
      rw [macroIndexBlock_translate_edge]
      exact .edge (g + u) i hm
  | merge hB hC p hpB hpC ihB ihC =>
      rw [macroIndexBlock_translate_hull]
      exact .merge ihB ihC (g + p) (macroIndexBlock_contains_translate g hpB)
        (macroIndexBlock_contains_translate g hpC)

theorem macroMergeCluster_pullback_iff {d : ℕ} (g : Site d)
    (mark : Site d → Fin d → Prop) (B : MacroIndexBlock d) :
    MacroMergeCluster (pullbackMark g mark) B ↔ MacroMergeCluster mark (macroIndexBlockTranslate g B) := by
  constructor
  · exact MacroMergeCluster.translate_pullback
  · intro h
    have hsource : MacroMergeCluster (pullbackMark (-g) (pullbackMark g mark))
        (macroIndexBlockTranslate g B) := by rw [pullbackMark_neg_cancel]; exact h
    have hback := hsource.translate_pullback
    rw [macroIndexBlock_translate_neg_cancel] at hback
    exact hback

theorem macroMergeEquivalent_pullback_iff {d : ℕ} (g : Site d)
    (mark : Site d → Fin d → Prop) (u v : Site d) :
    MacroMergeEquivalent (pullbackMark g mark) u v ↔ MacroMergeEquivalent mark (g + u) (g + v) := by
  constructor
  · rintro ⟨B, hB, hu, hv⟩
    exact ⟨macroIndexBlockTranslate g B, hB.translate_pullback,
      macroIndexBlock_contains_translate g hu, macroIndexBlock_contains_translate g hv⟩
  · rintro ⟨B, hB, hu, hv⟩
    have hshift : macroIndexBlockTranslate g (macroIndexBlockTranslate (-g) B) = B := by
      simpa only [neg_neg] using macroIndexBlock_translate_neg_cancel (-g) B
    refine ⟨macroIndexBlockTranslate (-g) B,
      (macroMergeCluster_pullback_iff g mark _).mpr (by rw [hshift]; exact hB), ?_, ?_⟩
    · simpa only [neg_add_cancel_left] using macroIndexBlock_contains_translate (-g) hu
    · simpa only [neg_add_cancel_left] using macroIndexBlock_contains_translate (-g) hv

theorem MarkedPlaneExclusion.pullback {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (g : Site d) : MarkedPlaneExclusion (pullbackMark g mark) := by
  intro u v i hu hv hnear
  have hphysical : CoordinateDistLE 2 (g + u) (g + v) := (CoordinateDistLE.add_left_iff g u v).mpr hnear
  have heq := hexcl (g + u) (g + v) i hu hv hphysical
  change g i + u i = g i + v i at heq
  omega

/-- Equal complete local mark profiles give one common relative merged
block. Its translates are exactly the completed classes at u and v. -/
theorem exists_common_translated_macro_block {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u v : Site d)
    (hprofile : ∀ delta ∈ latticeCube d 1, ∀ i, mark (u + delta) i ↔ mark (v + delta) i) :
    ∃ B : MacroIndexBlock d, B.WidthAtMost 1 ∧
      MacroMergeCluster mark (macroIndexBlockTranslate u B) ∧
      MacroMergeCluster mark (macroIndexBlockTranslate v B) ∧
      (∀ w, (macroIndexBlockTranslate u B).Contains w ↔ MacroMergeEquivalent mark u w) ∧
      (∀ w, (macroIndexBlockTranslate v B).Contains w ↔ MacroMergeEquivalent mark v w) := by
  have hlocal : ∀ delta, MacroMergeEquivalent (pullbackMark u mark) 0 delta ↔
      MacroMergeEquivalent (pullbackMark v mark) 0 delta := by
    intro delta
    apply macroMergeEquivalent_iff_of_local_marks (hexcl.pullback u) (hexcl.pullback v) 0 ?_ delta
    intro w hw i
    have hd : w ∈ latticeCube d 1 := by
      simpa only [sub_zero] using (coordinateDistLE_iff_sub_mem_cube w 0).mp hw.symm
    exact hprofile w hd i
  obtain ⟨B, hB, hwidth, hclass⟩ := macroMergeClass_is_finite_block (hexcl.pullback u) 0
  have hzero : B.Contains 0 := (hclass 0).mpr (MacroMergeEquivalent.refl _ _)
  have hBv : MacroMergeCluster (pullbackMark v mark) B := by
    apply hB.transport
    intro w hw i hm
    have hd : w ∈ latticeCube d 1 := by
      have hdist := MacroIndexBlock.distance_of_width hwidth hw hzero
      simpa only [sub_zero] using (coordinateDistLE_iff_sub_mem_cube w 0).mp hdist
    exact (hprofile w hd i).mp hm
  have htranslated (a : Site d)
      (ha : ∀ z, B.Contains z ↔ MacroMergeEquivalent (pullbackMark a mark) 0 z) :
      ∀ w, (macroIndexBlockTranslate a B).Contains w ↔ MacroMergeEquivalent mark a w := by
    intro w
    rw [macroIndexBlock_contains_translate_iff]
    have heq : a + (w - a) = w := by abel
    simpa only [add_zero, heq] using (ha (w - a)).trans (macroMergeEquivalent_pullback_iff a mark 0 (w - a))
  exact ⟨B, hwidth, hB.translate_pullback, hBv.translate_pullback,
    htranslated u hclass, htranslated v (fun z => (hclass z).trans (hlocal z))⟩





end ContinuousRectangleTilings


