-- Prove2me | Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
-- name    : RectangleTilingsActualMarkProfiles
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:47:05.561478+00:00
-- url     : https://prove2.me/theorems/e396c47b-230e-52d6-979d-0cbbf56a7ab2
-- title:
--   RectangleTilingsActualMarkProfiles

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
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Actual coarse-face mark profiles

Actual marks depend on reach-expanded tangential face windows. This file
characterizes those witness windows and uses their finite index endpoints
for local mark profiles. A repeated local profile on adjacent anchors
forces the merged carrier to occupy one cell along that variable axis.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Adjacent equal local axis-mark profiles cannot support a merge in
that axis: a mark would occur on two different nearby parallel planes. -/
theorem MacroMergeCluster.axis_width_zero_of_profile_agreement
    {d : ℕ} {mark : Site d → Fin d → Prop} {B : MacroIndexBlock d} {center : Site d}
    (j : Fin d) (hexcl : MarkedPlaneExclusion mark)
    (hB : MacroMergeCluster mark B) (hc : B.Contains center)
    (hprofile : ∀ w, CoordinateDistLE 1 center w →
      (mark w j ↔ mark (w + Pi.single j (1 : ℤ)) j)) :
    B.upper j = B.lower j := by
  have hnone : ∀ w, B.Contains w → ¬ mark w j := by
    intro w hw hm
    let v : Site d := w + Pi.single j (1 : ℤ)
    have hnear : CoordinateDistLE 1 center w :=
      MacroIndexBlock.distance_of_width (hB.width_one hexcl) hc hw
    have hm' : mark v j := (hprofile w hnear).mp hm
    have hclose : CoordinateDistLE 2 w v := by
      intro i
      change |w i - (w i + (Pi.single j (1 : ℤ) : Site d) i)| ≤ (2 : ℤ)
      by_cases hij : i = j
      · subst i; simp only [Pi.single_eq_same]; rw [abs_le]; constructor <;> omega
      · simp [hij]
    have heq : w j = v j := hexcl w v j hm hm' hclose
    have hvj : v j = w j + 1 := by simp only [v, Pi.add_apply, Pi.single_eq_same]
    omega
  have hvalid := (hc j).1.trans (hc j).2
  by_contra hne
  obtain ⟨w, hw, hm, _⟩ := hB.witnessed j (B.lower j + 1) (by omega) (by omega)
  exact hnone w hw hm

private theorem interval_nearby_site_iff {lower upper anchor radius : ℤ}
    (hinterval : lower < upper) (hradius : 0 ≤ radius) :
    (∃ w : ℤ, lower ≤ w ∧ w < upper ∧ |w - anchor| ≤ radius) ↔
      lower - radius ≤ anchor ∧ anchor < upper + radius := by
  constructor
  · rintro ⟨w, hlo, hhi, hnear⟩
    have habs := abs_le.mp hnear
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨max lower (anchor - radius), le_max_left _ _, ?_, ?_⟩
    · omega
    · rw [abs_le]
      constructor <;> omega

def physicalFaceLevel {d : ℕ} (C : HalfOpenLatticeBox d) (i : Fin d) (upper : Bool) : ℤ :=
  if upper then C.upper i else C.lower i

def adjacentFaceCoordinate {d : ℕ} (C : HalfOpenLatticeBox d) (i : Fin d) (upper : Bool) : ℤ :=
  if upper then C.upper i - 1 else C.lower i

def faceWitnessWindow {d : ℕ} (R : Box d) (C : HalfOpenLatticeBox d)
    (i : Fin d) (upper : Bool) (reach margin : ℕ) : HalfOpenLatticeBox d :=
  ⟨fun j => if j = i then
      max (physicalFaceLevel C i upper - (margin : ℤ) - (R i : ℤ))
        (adjacentFaceCoordinate C i upper - (reach : ℤ))
    else C.lower j - (reach : ℤ),
   fun j => if j = i then
      min (physicalFaceLevel C i upper + (margin : ℤ) - (R i : ℤ) + 1)
        (adjacentFaceCoordinate C i upper + (reach : ℤ) + 1)
    else C.upper j + (reach : ℤ)⟩

def FaceWitnessAt {d : ℕ} (R : Box d) (C : HalfOpenLatticeBox d)
    (i : Fin d) (upper : Bool) (reach margin : ℕ) (anchor : Site d) : Prop :=
  ∃ w : Site d, w ∈ C.cells ∧ w i = adjacentFaceCoordinate C i upper ∧
    CoordinateDistLE reach w anchor ∧
    |physicalFaceLevel C i upper - (anchor i + (R i : ℤ))| ≤ (margin : ℤ)

theorem mem_faceWitnessWindow_iff {d : ℕ} (R : Box d) (C : HalfOpenLatticeBox d)
    (i : Fin d) (upper : Bool) (reach margin : ℕ) (anchor : Site d) :
    anchor ∈ (faceWitnessWindow R C i upper reach margin).cells ↔
      (|adjacentFaceCoordinate C i upper - anchor i| ≤ (reach : ℤ) ∧
        |physicalFaceLevel C i upper - (anchor i + (R i : ℤ))| ≤ (margin : ℤ)) ∧
      ∀ j, j ≠ i → C.lower j - (reach : ℤ) ≤ anchor j ∧
        anchor j < C.upper j + (reach : ℤ) := by
  constructor
  · intro h
    have hn := h i
    simp only [faceWitnessWindow] at hn
    change max (physicalFaceLevel C i upper - (margin : ℤ) - (R i : ℤ))
      (adjacentFaceCoordinate C i upper - (reach : ℤ)) ≤ anchor i ∧
      anchor i < min (physicalFaceLevel C i upper + (margin : ℤ) - (R i : ℤ) + 1)
        (adjacentFaceCoordinate C i upper + (reach : ℤ) + 1) at hn
    refine ⟨?_, ?_⟩
    · rw [abs_le, abs_le]
      constructor <;> constructor <;> omega
    · intro j hji
      simpa only [faceWitnessWindow, if_neg hji] using h j
  · rintro ⟨⟨hreach, hmargin⟩, htangent⟩ j
    by_cases hji : j = i
    · subst j
      have hr := abs_le.mp hreach
      have hm := abs_le.mp hmargin
      simp only [faceWitnessWindow]
      change max (physicalFaceLevel C i upper - (margin : ℤ) - (R i : ℤ))
        (adjacentFaceCoordinate C i upper - (reach : ℤ)) ≤ anchor i ∧
        anchor i < min (physicalFaceLevel C i upper + (margin : ℤ) - (R i : ℤ) + 1)
          (adjacentFaceCoordinate C i upper + (reach : ℤ) + 1)
      constructor <;> omega
    · simpa only [faceWitnessWindow, if_neg hji] using htangent j hji

private theorem interval_max_nearby {lower upper anchor radius : ℤ}
    (hinterval : lower < upper) (hradius : 0 ≤ radius)
    (hbounds : lower - radius ≤ anchor ∧ anchor < upper + radius) :
    lower ≤ max lower (anchor - radius) ∧ max lower (anchor - radius) < upper ∧
      |max lower (anchor - radius) - anchor| ≤ radius := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · constructor
    · omega
    · constructor <;> omega

/-- Exact physical face-witness characterization, including the expanded
tangential endpoints and the integer site adjacent to an upper face. -/
theorem faceWitnessAt_iff_mem_window {d : ℕ} (R : Box d) (C : HalfOpenLatticeBox d)
    (hC : ∀ j, C.lower j < C.upper j) (i : Fin d) (upper : Bool)
    (reach margin : ℕ) (anchor : Site d) :
    FaceWitnessAt R C i upper reach margin anchor ↔
      anchor ∈ (faceWitnessWindow R C i upper reach margin).cells := by
  rw [mem_faceWitnessWindow_iff]
  constructor
  · rintro ⟨w, hw, hwi, hnear, hmargin⟩
    refine ⟨⟨by simpa only [hwi] using hnear i, hmargin⟩, ?_⟩
    intro j _
    exact (interval_nearby_site_iff (hC j) (Nat.cast_nonneg reach)).mp
      ⟨w j, (hw j).1, (hw j).2, hnear j⟩
  · rintro ⟨hnormal, htangent⟩
    let w : Site d := fun j => if j = i then adjacentFaceCoordinate C i upper
      else max (C.lower j) (anchor j - (reach : ℤ))
    have hnC : C.lower i ≤ adjacentFaceCoordinate C i upper ∧
        adjacentFaceCoordinate C i upper < C.upper i := by
      have hi := hC i
      cases upper <;> simp only [adjacentFaceCoordinate, ↓reduceIte] <;> omega
    have hwC : w ∈ C.cells := by
      intro j
      by_cases hji : j = i
      · subst j; simpa only [w, if_pos rfl] using hnC
      · have hj := interval_max_nearby (hC j) (Nat.cast_nonneg reach) (htangent j hji)
        simpa only [w, if_neg hji] using (show C.lower j ≤ max (C.lower j) (anchor j - (reach : ℤ)) ∧
          max (C.lower j) (anchor j - (reach : ℤ)) < C.upper j from ⟨hj.1, hj.2.1⟩)
    have hwnear : CoordinateDistLE reach w anchor := by
      intro j
      by_cases hji : j = i
      · subst j; simpa only [w, if_pos rfl] using hnormal.1
      · have hj := interval_max_nearby (hC j) (Nat.cast_nonneg reach) (htangent j hji)
        simpa only [w, if_neg hji] using hj.2.2
    exact ⟨w, hwC, by simp only [w, if_pos rfl], hwnear, hnormal.2⟩

private theorem periodicGrid_plane_eq_anchor_add {d : ℕ} (R : Box d) (phase : Offset R)
    (u : Site d) (i : Fin d) :
    offsetVector phase i + (u i + 1) * (R i : ℤ) = periodicGridAnchor R phase u i + (R i : ℤ) := by
  unfold periodicGridAnchor
  ring

/-- A complete nearby chart uses all its actual coarse boxes, rather than
discarding neighbors because their cell interiors are disjoint. -/
theorem macroGridFaceMarked_iff_chart_windows {d : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d)
    (hboxes : ∀ s w, w ∈ (boxes s).cells → boxes w = boxes s)
    (chart : Finset (HalfOpenLatticeBox d))
    (hreal : ∀ C ∈ chart, ∃ s, boxes s = C)
    (hpositive : ∀ C ∈ chart, ∀ j, C.lower j < C.upper j)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (u : Site d) (i : Fin d)
    (hcomplete : ∀ w, CoordinateDistLE reach w (periodicGridAnchor R phase u) → boxes w ∈ chart) :
    MacroGridFaceMarked boxes R phase reach margin u i ↔
      ∃ C ∈ chart, ∃ upper : Bool,
        periodicGridAnchor R phase u ∈ (faceWitnessWindow R C i upper reach margin).cells := by
  constructor
  · rintro ⟨w, upper, ⟨hw, hadj⟩, hnear, hmargin⟩
    have hC := hcomplete w hnear
    refine ⟨boxes w, hC, upper,
      (faceWitnessAt_iff_mem_window R (boxes w) (hpositive _ hC) i upper reach margin _).mp ?_⟩
    refine ⟨w, hw, ?_, hnear, ?_⟩
    · cases upper <;> simp [adjacentFaceCoordinate] at hadj ⊢ <;> omega
    · change |coarseFaceLevel boxes w i upper -
        (periodicGridAnchor R phase u i + (R i : ℤ))| ≤ (margin : ℤ)
      rw [← periodicGrid_plane_eq_anchor_add]
      exact hmargin
  · rintro ⟨C, hC, upper, hwindow⟩
    obtain ⟨w, hw, hwi, hnear, hmargin⟩ :=
      (faceWitnessAt_iff_mem_window R C (hpositive _ hC) i upper reach margin _).mpr hwindow
    obtain ⟨s, hs⟩ := hreal C hC
    have hlabel : boxes w = C := (hboxes s w (by simpa only [hs] using hw)).trans hs
    refine ⟨w, upper, ⟨by simpa only [hlabel] using hw, ?_⟩, hnear, ?_⟩
    · rw [hlabel]
      cases upper <;> simp [adjacentFaceCoordinate] at hwi ⊢ <;> omega
    · rw [periodicGrid_plane_eq_anchor_add]
      simpa only [coarseFaceLevel, physicalFaceLevel, hlabel] using hmargin

def ceilGridIndex (mesh threshold : ℤ) : ℤ := -((-threshold) / mesh)

theorem ceilGridIndex_le_iff {mesh threshold k : ℤ} (hmesh : 0 < mesh) :
    ceilGridIndex mesh threshold ≤ k ↔ threshold ≤ k * mesh := by
  constructor
  · intro h
    have hneg : -k ≤ (-threshold) / mesh := by dsimp [ceilGridIndex] at h; omega
    have hmul := (Int.le_ediv_iff_mul_le hmesh).mp hneg
    nlinarith
  · intro h
    have hmul : (-k) * mesh ≤ -threshold := by nlinarith
    have hneg := (Int.le_ediv_iff_mul_le hmesh).mpr hmul
    dsimp [ceilGridIndex]
    omega

theorem lt_ceilGridIndex_iff {mesh threshold k : ℤ} (hmesh : 0 < mesh) :
    k < ceilGridIndex mesh threshold ↔ k * mesh < threshold := by
  constructor
  · intro h
    by_contra hbad
    have hle := (ceilGridIndex_le_iff hmesh).mpr (show threshold ≤ k * mesh by omega)
    omega
  · intro h
    by_contra hbad
    have hle := (ceilGridIndex_le_iff hmesh).mp (show ceilGridIndex mesh threshold ≤ k by omega)
    omega

def gridIndexWindow {d : ℕ} (R : Box d) (phase : Offset R) (W : HalfOpenLatticeBox d) :
    HalfOpenLatticeBox d :=
  ⟨fun j => ceilGridIndex (R j : ℤ) (W.lower j - offsetVector phase j),
   fun j => ceilGridIndex (R j : ℤ) (W.upper j - offsetVector phase j)⟩

theorem mem_gridIndexWindow_iff {d : ℕ} (R : Box d) (phase : Offset R)
    (W : HalfOpenLatticeBox d) (u : Site d) :
    u ∈ (gridIndexWindow R phase W).cells ↔ periodicGridAnchor R phase u ∈ W.cells := by
  constructor
  · intro h j
    have hj := h j
    have hpos : 0 < (R j : ℤ) := by exact_mod_cast (R j).property
    have hlo := (ceilGridIndex_le_iff hpos).mp hj.1
    have hhi := (lt_ceilGridIndex_iff hpos).mp hj.2
    change W.lower j ≤ offsetVector phase j + u j * (R j : ℤ) ∧
      offsetVector phase j + u j * (R j : ℤ) < W.upper j
    constructor <;> omega
  · intro h j
    have hj := h j
    change W.lower j ≤ offsetVector phase j + u j * (R j : ℤ) ∧
      offsetVector phase j + u j * (R j : ℤ) < W.upper j at hj
    have hpos : 0 < (R j : ℤ) := by exact_mod_cast (R j).property
    exact ⟨(ceilGridIndex_le_iff hpos).mpr (by omega), (lt_ceilGridIndex_iff hpos).mpr (by omega)⟩

/-- An explicit finite chart of all coarse boxes visible from the given
finite collection of grid-edge origins. -/
def actualWitnessChart {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (R : Box d) (phase : Offset R) (reach : ℕ) (origins : Finset (Site d)) :
    Finset (HalfOpenLatticeBox d) := by
  classical
  exact (origins.biUnion (fun u => (latticeCube d reach).image
    (fun z => periodicGridAnchor R phase u + z))).image boxes

theorem actualWitnessChart_real {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (R : Box d) (phase : Offset R) (reach : ℕ) (origins : Finset (Site d))
    {C : HalfOpenLatticeBox d} (hC : C ∈ actualWitnessChart boxes R phase reach origins) :
    ∃ s, boxes s = C := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hC
  exact ⟨s, hs⟩

theorem actualWitnessChart_complete {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (R : Box d) (phase : Offset R) (reach : ℕ) (origins : Finset (Site d))
    {u : Site d} (hu : u ∈ origins) {w : Site d}
    (hnear : CoordinateDistLE reach w (periodicGridAnchor R phase u)) :
    boxes w ∈ actualWitnessChart boxes R phase reach origins := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨w, Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩, rfl⟩
  exact Finset.mem_image.mpr ⟨w - periodicGridAnchor R phase u,
    (coordinateDistLE_iff_sub_mem_cube _ _).mp hnear, by abel⟩

def actualMarkIndexWindows {d : ℕ} (chart : Finset (HalfOpenLatticeBox d))
    (R : Box d) (phase : Offset R) (reach margin : ℕ) : Finset (HalfOpenLatticeBox d) := by
  classical
  exact chart.biUnion (fun C => Finset.univ.image (fun p : Fin d × Bool =>
    gridIndexWindow R phase (faceWitnessWindow R C p.1 p.2 reach margin)))

theorem mem_actualMarkIndexWindows {d : ℕ} (chart : Finset (HalfOpenLatticeBox d))
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    {C : HalfOpenLatticeBox d} (hC : C ∈ chart) (i : Fin d) (upper : Bool) :
    gridIndexWindow R phase (faceWitnessWindow R C i upper reach margin) ∈
      actualMarkIndexWindows chart R phase reach margin := by
  classical
  exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image.mpr ⟨(i, upper), Finset.mem_univ _, rfl⟩⟩

/-- Every endpoint is shifted by -1, 0 and 1 to control all edge origins
in the one-step neighborhood used by the completed-cluster locality lemma. -/
def shiftedWindowCuts {d : ℕ} (windows : Finset (HalfOpenLatticeBox d)) (j : Fin d) : Finset ℤ :=
  windows.biUnion (fun W =>
    { W.lower j - 1, W.lower j, W.lower j + 1, W.upper j - 1, W.upper j, W.upper j + 1 })

theorem shifted_endpoint_mem {d : ℕ} (windows : Finset (HalfOpenLatticeBox d))
    {W : HalfOpenLatticeBox d} (hW : W ∈ windows) (j : Fin d) {a delta : ℤ}
    (ha : a = W.lower j ∨ a = W.upper j) (hdelta : |delta| ≤ 1) :
    a - delta ∈ shiftedWindowCuts windows j := by
  apply Finset.mem_biUnion.mpr
  refine ⟨W, hW, ?_⟩
  have hd := abs_le.mp hdelta
  rcases ha with rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem anchorIntervalProfile_compare {d : ℕ} (cuts : Fin d → Finset ℤ)
    {u v : Site d} (heq : anchorIntervalProfile cuts u = anchorIntervalProfile cuts v)
    (j : Fin d) {a : ℤ} (ha : a ∈ cuts j) : a ≤ u j ↔ a ≤ v j := by
  have hcard := congrArg Fin.val (congrFun heq j)
  change ((cuts j).filter (fun q => q ≤ u j)).card =
    ((cuts j).filter (fun q => q ≤ v j)).card at hcard
  have hfilter : (cuts j).filter (fun q => q ≤ u j) = (cuts j).filter (fun q => q ≤ v j) := by
    by_cases huv : u j ≤ v j
    · apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨hq, hqu⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hq, hqu.trans huv⟩
      · omega
    · symm
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨hq, hqv⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hq, hqv.trans (by omega)⟩
      · omega
  have hmem : a ∈ (cuts j).filter (fun q => q ≤ u j) ↔
      a ∈ (cuts j).filter (fun q => q ≤ v j) := by rw [hfilter]
  simpa only [Finset.mem_filter, ha, true_and] using hmem

theorem shiftedWindow_mem_congr {d : ℕ} (windows : Finset (HalfOpenLatticeBox d))
    {W : HalfOpenLatticeBox d} (hW : W ∈ windows) {u v : Site d}
    (heq : anchorIntervalProfile (shiftedWindowCuts windows) u =
      anchorIntervalProfile (shiftedWindowCuts windows) v)
    (delta : Site d) (hdelta : delta ∈ latticeCube d 1) :
    u + delta ∈ W.cells ↔ v + delta ∈ W.cells := by
  have hcomparisons (j : Fin d) :
      (W.lower j - delta j ≤ u j ↔ W.lower j - delta j ≤ v j) ∧
      (W.upper j - delta j ≤ u j ↔ W.upper j - delta j ≤ v j) := by
    have hd := (mem_latticeCube delta).mp hdelta j
    exact ⟨anchorIntervalProfile_compare _ heq j
        (shifted_endpoint_mem windows hW j (Or.inl rfl) hd),
      anchorIntervalProfile_compare _ heq j
        (shifted_endpoint_mem windows hW j (Or.inr rfl) hd)⟩
  constructor <;> intro h j
  · have hj := h j
    have hc := hcomparisons j
    change W.lower j ≤ u j + delta j ∧ u j + delta j < W.upper j at hj
    change W.lower j ≤ v j + delta j ∧ v j + delta j < W.upper j
    constructor <;> omega
  · have hj := h j
    have hc := hcomparisons j
    change W.lower j ≤ v j + delta j ∧ v j + delta j < W.upper j at hj
    change W.lower j ≤ u j + delta j ∧ u j + delta j < W.upper j
    constructor <;> omega

/-- Equal shifted endpoint labels give the actual complete one-step mark
profile, provided both neighborhoods use the certified finite chart. -/
theorem actualMarkProfile_congr {d : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d)
    (hboxes : ∀ s w, w ∈ (boxes s).cells → boxes w = boxes s)
    (chart : Finset (HalfOpenLatticeBox d))
    (hreal : ∀ C ∈ chart, ∃ s, boxes s = C)
    (hpositive : ∀ C ∈ chart, ∀ j, C.lower j < C.upper j)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (u v : Site d)
    (heq : anchorIntervalProfile (shiftedWindowCuts (actualMarkIndexWindows chart R phase reach margin)) u =
      anchorIntervalProfile (shiftedWindowCuts (actualMarkIndexWindows chart R phase reach margin)) v)
    (hcompleteu : ∀ delta ∈ latticeCube d 1, ∀ w,
      CoordinateDistLE reach w (periodicGridAnchor R phase (u + delta)) → boxes w ∈ chart)
    (hcompletev : ∀ delta ∈ latticeCube d 1, ∀ w,
      CoordinateDistLE reach w (periodicGridAnchor R phase (v + delta)) → boxes w ∈ chart) :
    ∀ delta ∈ latticeCube d 1, ∀ i : Fin d,
      MacroGridFaceMarked boxes R phase reach margin (u + delta) i ↔
        MacroGridFaceMarked boxes R phase reach margin (v + delta) i := by
  intro delta hd i
  have hleft := macroGridFaceMarked_iff_chart_windows boxes hboxes chart hreal hpositive
    R phase reach margin (u + delta) i (hcompleteu delta hd)
  have hright := macroGridFaceMarked_iff_chart_windows boxes hboxes chart hreal hpositive
    R phase reach margin (v + delta) i (hcompletev delta hd)
  rw [hleft, hright]
  constructor
  · rintro ⟨C, hC, upper, hwindow⟩
    refine ⟨C, hC, upper, (mem_gridIndexWindow_iff R phase _ _).mp ?_⟩
    exact (shiftedWindow_mem_congr _ (mem_actualMarkIndexWindows chart R phase reach margin hC i upper)
      heq delta hd).mp ((mem_gridIndexWindow_iff R phase _ _).mpr hwindow)
  · rintro ⟨C, hC, upper, hwindow⟩
    refine ⟨C, hC, upper, (mem_gridIndexWindow_iff R phase _ _).mp ?_⟩
    exact (shiftedWindow_mem_congr _ (mem_actualMarkIndexWindows chart R phase reach margin hC i upper)
      heq delta hd).mpr ((mem_gridIndexWindow_iff R phase _ _).mpr hwindow)



theorem MacroMergeCluster.axis_width_zero_of_shifted_profile_agreement
    {d : ℕ} {mark : Site d → Fin d → Prop} {B : MacroIndexBlock d} {center : Site d}
    (j : Fin d) (hexcl : MarkedPlaneExclusion mark)
    (hB : MacroMergeCluster mark B) (hc : B.Contains center)
    (hprofile : ∀ delta ∈ latticeCube d 1,
      mark (center + delta) j ↔ mark ((center + Pi.single j (1 : ℤ)) + delta) j) :
    B.upper j = B.lower j := by
  apply hB.axis_width_zero_of_profile_agreement j hexcl hc
  intro w hw
  have hd : w - center ∈ latticeCube d 1 := (coordinateDistLE_iff_sub_mem_cube w center).mp hw.symm
  have heq₁ : center + (w - center) = w := by abel
  have heq₂ : (center + Pi.single j (1 : ℤ)) + (w - center) = w + Pi.single j (1 : ℤ) := by abel
  simpa only [heq₁, heq₂] using hprofile (w - center) hd

/-- Completely explicit finite localization: neighborhood membership in
`origins` discharges the chart-completeness hypotheses. -/
theorem actualMarkProfile_congr_on_origins {d : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d)
    (hboxes : ∀ s w, w ∈ (boxes s).cells → boxes w = boxes s)
    (hpositive : ∀ s j, (boxes s).lower j < (boxes s).upper j)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (origins : Finset (Site d)) (u v : Site d)
    (heq : anchorIntervalProfile (shiftedWindowCuts (actualMarkIndexWindows
        (actualWitnessChart boxes R phase reach origins) R phase reach margin)) u =
      anchorIntervalProfile (shiftedWindowCuts (actualMarkIndexWindows
        (actualWitnessChart boxes R phase reach origins) R phase reach margin)) v)
    (hu : ∀ delta ∈ latticeCube d 1, u + delta ∈ origins)
    (hv : ∀ delta ∈ latticeCube d 1, v + delta ∈ origins) :
    ∀ delta ∈ latticeCube d 1, ∀ i : Fin d,
      MacroGridFaceMarked boxes R phase reach margin (u + delta) i ↔
        MacroGridFaceMarked boxes R phase reach margin (v + delta) i := by
  have hchartpos : ∀ C ∈ actualWitnessChart boxes R phase reach origins,
      ∀ j, C.lower j < C.upper j := by
    intro C hC j
    obtain ⟨s, hs⟩ := actualWitnessChart_real boxes R phase reach origins hC
    simpa only [hs] using hpositive s j
  exact actualMarkProfile_congr boxes hboxes _
    (fun C hC => actualWitnessChart_real boxes R phase reach origins hC) hchartpos
    R phase reach margin u v heq
    (fun delta hd w hw => actualWitnessChart_complete boxes R phase reach origins (hu delta hd) hw)
    (fun delta hd w hw => actualWitnessChart_complete boxes R phase reach origins (hv delta hd) hw)







end ContinuousRectangleTilings


