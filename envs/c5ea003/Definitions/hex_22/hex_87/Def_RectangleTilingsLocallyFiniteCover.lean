-- Prove2me | Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
-- name    : RectangleTilingsLocallyFiniteCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:52.675185+00:00
-- url     : https://prove2.me/theorems/2287cf3c-87bc-5579-9fb0-507e307ec99d
-- title:
--   RectangleTilingsLocallyFiniteCover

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
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Subdivision of a lattice cover with bounded marker radius

The boxes meeting an owner have centers within twice the box radius. A
site chart of three times the radius contains the owner and all of those
interacting boxes, so the finite subdivisions agree on that owner.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace CoordinateDistLE

theorem refl {d : ℕ} (R : ℕ) (a : Site d) : CoordinateDistLE R a a := by
  intro k
  simpa only [sub_self, abs_zero] using (Nat.cast_nonneg R : (0 : ℤ) ≤ R)

theorem symm {d R : ℕ} {a b : Site d} (h : CoordinateDistLE R a b) :
    CoordinateDistLE R b a := by
  intro k
  simpa only [← neg_sub (a k) (b k), abs_neg] using h k

theorem mono {d R S : ℕ} {a b : Site d} (h : CoordinateDistLE R a b) (hle : R ≤ S) :
    CoordinateDistLE S a b := by
  intro k
  exact (h k).trans (by exact_mod_cast hle)

theorem triangle {d R S : ℕ} {a b c : Site d} (hab : CoordinateDistLE R a b)
    (hbc : CoordinateDistLE S b c) : CoordinateDistLE (R + S) a c := by
  intro k
  have h₁ := abs_le.mp (hab k)
  have h₂ := abs_le.mp (hbc k)
  rw [Nat.cast_add, abs_le]
  constructor <;> omega

theorem add_left_iff {d R : ℕ} (g a b : Site d) :
    CoordinateDistLE R (g + a) (g + b) ↔ CoordinateDistLE R a b := by
  simp only [CoordinateDistLE, Pi.add_apply, add_sub_add_left_eq_sub]

end CoordinateDistLE

namespace HalfOpenLatticeBox

def translate {d : ℕ} (g : Site d) (B : HalfOpenLatticeBox d) : HalfOpenLatticeBox d :=
  ⟨g + B.lower, g + B.upper⟩

theorem mem_translate_iff {d : ℕ} (g x : Site d) (B : HalfOpenLatticeBox d) :
    g + x ∈ (B.translate g).cells ↔ x ∈ B.cells := by
  simp only [cells, Set.mem_setOf_eq, translate, Pi.add_apply, add_le_add_iff_left, add_lt_add_iff_left]

theorem translate_neg_cancel {d : ℕ} (g : Site d) (B : HalfOpenLatticeBox d) :
    (B.translate g).translate (-g) = B := by
  apply HalfOpenLatticeBox.ext <;> simp [translate, ← add_assoc]

end HalfOpenLatticeBox

/-- The marker centers in a finite lattice cube about `center`. -/
noncomputable def markerChart {d : ℕ} (markers : Set (Site d)) (R : ℕ) (center : Site d) :
    Finset (Site d) := by
  classical
  exact ((latticeCube d R).image fun v => center + v).filter (fun s => s ∈ markers)

theorem mem_markerChart {d R : ℕ} {markers : Set (Site d)} {center s : Site d} :
    s ∈ markerChart markers R center ↔ s ∈ markers ∧ CoordinateDistLE R s center := by
  classical
  unfold markerChart
  rw [Finset.mem_filter, coordinateDistLE_iff_sub_mem_cube]
  constructor
  · rintro ⟨hmem, hs⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨hs, by rwa [show center + g - center = g by abel]⟩
  · rintro ⟨hs, hd⟩
    exact ⟨Finset.mem_image.mpr ⟨s - center, hd, by abel⟩, hs⟩

private theorem mem_ownedGridBoxes_iff_of_chart_data {d : ℕ} {chart : Finset (Site d)}
    {boxes otherBoxes : Site d → HalfOpenLatticeBox d} {priority otherPriority : Site d → ℕ}
    (hboxes : ∀ t ∈ chart, boxes t = otherBoxes t)
    (hpriority : ∀ t ∈ chart, priority t = otherPriority t)
    (s : Site d) (B : HalfOpenLatticeBox d) :
    (s, B) ∈ ownedGridBoxes chart boxes priority ↔
      (s, B) ∈ ownedGridBoxes chart otherBoxes otherPriority := by
  classical
  by_cases hs : s ∈ chart
  · have hfilter : chart.filter (fun t => ((boxes s).cells ∩ (boxes t).cells).Nonempty) =
        chart.filter (fun t => ((otherBoxes s).cells ∩ (otherBoxes t).cells).Nonempty) := by
      apply Finset.filter_congr
      intro t ht
      rw [hboxes s hs, hboxes t ht]
    have hlevels : interactingBoxLevels chart boxes s = interactingBoxLevels chart otherBoxes s := by
      funext k
      have hunion :
          (chart.filter (fun t => ((boxes s).cells ∩ (boxes t).cells).Nonempty)).biUnion
            (fun t => {(boxes t).lower k, (boxes t).upper k}) =
          (chart.filter (fun t => ((otherBoxes s).cells ∩ (otherBoxes t).cells).Nonempty)).biUnion
            (fun t => {(otherBoxes t).lower k, (otherBoxes t).upper k}) := by
        apply Finset.biUnion_congr hfilter
        intro t ht
        rw [hboxes t (Finset.mem_filter.mp ht).1]
      unfold interactingBoxLevels
      dsimp only
      rw [hunion, hboxes s hs]
    have howner (z : Site d) : BoxOwnsSite chart boxes priority s z ↔
        BoxOwnsSite chart otherBoxes otherPriority s z := by
      constructor
      · rintro ⟨_, hz, hmin⟩
        refine ⟨hs, by simpa only [hboxes s hs] using hz, ?_⟩
        intro t ht hzt
        rw [← hpriority s hs, ← hpriority t ht]
        exact hmin t ht (by simpa only [hboxes t ht] using hzt)
      · rintro ⟨_, hz, hmin⟩
        refine ⟨hs, by simpa only [hboxes s hs] using hz, ?_⟩
        intro t ht hzt
        rw [hpriority s hs, hpriority t ht]
        exact hmin t ht (by simpa only [hboxes t ht] using hzt)
    simp only [mem_ownedGridBoxes, hlevels, howner]
  · simp only [mem_ownedGridBoxes, hs, false_and]

private theorem interactingBoxLevel_translate {d : ℕ} {chart other : Finset (Site d)}
    {boxes otherBoxes : Site d → HalfOpenLatticeBox d} (g : Site d)
    (hchart : ∀ t ∈ chart, g + t ∈ other)
    (hboxes : ∀ t ∈ chart, otherBoxes (g + t) = (boxes t).translate g)
    {s : Site d} (hs : s ∈ chart) {k : Fin d} {q : ℤ}
    (hq : q ∈ interactingBoxLevels chart boxes s k) :
    g k + q ∈ interactingBoxLevels other otherBoxes (g + s) k := by
  obtain ⟨t, ht, hinter, heq⟩ := interactingBoxLevel_source hs hq
  have hlevels : (otherBoxes (g + t)).lower k ∈ interactingBoxLevels other otherBoxes (g + s) k ∧
      (otherBoxes (g + t)).upper k ∈ interactingBoxLevels other otherBoxes (g + s) k := by
    rcases hinter with rfl | ⟨x, hxs, hxt⟩
    · exact own_endpoints_mem_interactingBoxLevels other otherBoxes _ k
    · apply endpoints_mem_interactingBoxLevels other otherBoxes (hchart t ht) _ k
      refine ⟨g + x, ?_, ?_⟩
      · rw [hboxes s hs]
        exact (HalfOpenLatticeBox.mem_translate_iff g x (boxes s)).mpr hxs
      · rw [hboxes t ht]
        exact (HalfOpenLatticeBox.mem_translate_iff g x (boxes t)).mpr hxt
  rcases heq with rfl | rfl
  · simpa only [hboxes t ht, HalfOpenLatticeBox.translate, Pi.add_apply] using hlevels.1
  · simpa only [hboxes t ht, HalfOpenLatticeBox.translate, Pi.add_apply] using hlevels.2

/-- A cover by marker boxes with a uniform center radius and distinct
priorities on boxes that overlap. -/
structure BoundedMarkerBoxCover (d : ℕ) where
  markers : Set (Site d)
  boxes : Site d → HalfOpenLatticeBox d
  priority : Site d → ℕ
  radius : ℕ
  covers : ∀ x : Site d, ∃ s ∈ markers, x ∈ (boxes s).cells
  within_radius : ∀ s ∈ markers, ∀ x ∈ (boxes s).cells, CoordinateDistLE radius x s
  priority_unique : ∀ s ∈ markers, ∀ t ∈ markers,
    ((boxes s).cells ∩ (boxes t).cells).Nonempty → priority s = priority t → s = t

namespace BoundedMarkerBoxCover

variable {d : ℕ} (C : BoundedMarkerBoxCover d)

/-- The chart used to construct the subdivision owned by `s`. -/
noncomputable def ownerChart (s : Site d) : Finset (Site d) :=
  markerChart C.markers (2 * C.radius) s

/-- The chart used to compare subdivisions at `x`. -/
noncomputable def siteChart (x : Site d) : Finset (Site d) :=
  markerChart C.markers (3 * C.radius) x

theorem mem_ownerChart {s t : Site d} :
    t ∈ C.ownerChart s ↔ t ∈ C.markers ∧ CoordinateDistLE (2 * C.radius) t s :=
  mem_markerChart (markers := C.markers) (R := 2 * C.radius) (center := s) (s := t)

theorem mem_siteChart {x t : Site d} :
    t ∈ C.siteChart x ↔ t ∈ C.markers ∧ CoordinateDistLE (3 * C.radius) t x :=
  mem_markerChart (markers := C.markers) (R := 3 * C.radius) (center := x) (s := t)

/-- A global box is retained by the finite subdivision in its owner's chart. -/
def retainedBoxes : Set (Site d × HalfOpenLatticeBox d) :=
  {e | e.1 ∈ C.ownerChart e.1 ∧
    e.2.IsGridCell (interactingBoxLevels (C.ownerChart e.1) C.boxes e.1) ∧
    ∃ x ∈ e.2.cells, BoxOwnsSite (C.ownerChart e.1) C.boxes C.priority e.1 x}

theorem mem_retainedBoxes {s : Site d} {B : HalfOpenLatticeBox d} :
    (s, B) ∈ C.retainedBoxes ↔ (s, B) ∈ ownedGridBoxes (C.ownerChart s) C.boxes C.priority :=
  (mem_ownedGridBoxes (cover := C.ownerChart s) (boxes := C.boxes) (priority := C.priority)
    (i := s) (B := B)).symm

theorem centers_near_of_overlap {s t : Site d} (hs : s ∈ C.markers) (ht : t ∈ C.markers)
    (hmeet : ((C.boxes s).cells ∩ (C.boxes t).cells).Nonempty) :
    CoordinateDistLE (2 * C.radius) t s := by
  obtain ⟨x, hxs, hxt⟩ := hmeet
  exact ((C.within_radius t ht x hxt).symm.triangle (C.within_radius s hs x hxs)).mono (by omega)

/-- An owner within radius of the site has the same subdivision in its own
chart and the wider chart about the site. -/
theorem retainedBox_iff_mem_siteChart {s x : Site d} (hs : s ∈ C.markers)
    (hsx : CoordinateDistLE C.radius s x) (B : HalfOpenLatticeBox d) :
    (s, B) ∈ C.retainedBoxes ↔ (s, B) ∈ ownedGridBoxes (C.siteChart x) C.boxes C.priority := by
  have howner : s ∈ C.ownerChart s := C.mem_ownerChart.mpr ⟨hs, CoordinateDistLE.refl _ _⟩
  have hsite : s ∈ C.siteChart x := C.mem_siteChart.mpr ⟨hs, hsx.mono (by omega)⟩
  have hmatch (t : Site d) (hmeet : ((C.boxes s).cells ∩ (C.boxes t).cells).Nonempty) :
      t ∈ C.ownerChart s ↔ t ∈ C.siteChart x := by
    constructor
    · intro ht
      obtain ⟨htm, hts⟩ := C.mem_ownerChart.mp ht
      exact C.mem_siteChart.mpr ⟨htm, (hts.triangle hsx).mono (by omega)⟩
    · intro ht
      have htm := (C.mem_siteChart.mp ht).1
      exact C.mem_ownerChart.mpr ⟨htm, C.centers_near_of_overlap hs htm hmeet⟩
  have hlocal : (s, B) ∈ ownedGridBoxes (C.ownerChart s) C.boxes C.priority ↔
      (s, B) ∈ ownedGridBoxes (C.siteChart x) C.boxes C.priority :=
    mem_ownedGridBoxes_iff_of_matching_charts (cover := C.ownerChart s) (other := C.siteChart x)
      (boxes := C.boxes) (priority := C.priority) (i := s)
      ⟨fun _ => hsite, fun _ => howner⟩ hmatch B
  exact (C.mem_retainedBoxes (s := s) (B := B)).trans hlocal

theorem owner_near_of_retainedBox {s x : Site d} {B : HalfOpenLatticeBox d}
    (hB : (s, B) ∈ C.retainedBoxes) (hx : x ∈ B.cells) :
    s ∈ C.markers ∧ CoordinateDistLE C.radius s x := by
  have hown := owner_of_mem_ownedGridBox (cover := C.ownerChart s) (boxes := C.boxes)
    (priority := C.priority) ((C.mem_retainedBoxes (s := s) (B := B)).mp hB) hx
  have hs := (C.mem_ownerChart.mp hown.1).1
  exact ⟨hs, (C.within_radius s hs x hown.2.1).symm⟩

theorem existsUnique_siteChartBox (x : Site d) :
    ∃! e : Site d × HalfOpenLatticeBox d,
      e ∈ ownedGridBoxes (C.siteChart x) C.boxes C.priority ∧ x ∈ e.2.cells := by
  have hpriority : ∀ s ∈ C.siteChart x, ∀ t ∈ C.siteChart x,
      ((C.boxes s).cells ∩ (C.boxes t).cells).Nonempty → C.priority s = C.priority t → s = t := by
    intro s hs t ht
    exact C.priority_unique s (C.mem_siteChart.mp hs).1 t (C.mem_siteChart.mp ht).1
  have hcover : ∃ s ∈ C.siteChart x, x ∈ (C.boxes s).cells := by
    obtain ⟨s, hs, hxs⟩ := C.covers x
    exact ⟨s, C.mem_siteChart.mpr ⟨hs, (C.within_radius s hs x hxs).symm.mono (by omega)⟩, hxs⟩
  exact existsUnique_ownedGridBox (priority := C.priority) hpriority hcover

/-- Each site is contained in exactly one box of the global subdivision. -/
theorem existsUnique_retainedBox (x : Site d) :
    ∃! e : Site d × HalfOpenLatticeBox d, e ∈ C.retainedBoxes ∧ x ∈ e.2.cells := by
  obtain ⟨⟨s, B⟩, ⟨hB, hxB⟩, hunique⟩ := C.existsUnique_siteChartBox x
  have hown := owner_of_mem_ownedGridBox (cover := C.siteChart x) (boxes := C.boxes)
    (priority := C.priority) hB hxB
  have hs := (C.mem_siteChart.mp hown.1).1
  have hsx := (C.within_radius s hs x hown.2.1).symm
  refine ⟨(s, B), ⟨(C.retainedBox_iff_mem_siteChart hs hsx B).mpr hB, hxB⟩, ?_⟩
  rintro ⟨t, D⟩ ⟨hD, hxD⟩
  obtain ⟨ht, htx⟩ := C.owner_near_of_retainedBox hD hxD
  exact hunique (t, D) ⟨(C.retainedBox_iff_mem_siteChart ht htx D).mp hD, hxD⟩

/-- The retained box through `x`, chosen from the finite site chart. -/
noncomputable def retainedBoxAt (x : Site d) : Site d × HalfOpenLatticeBox d :=
  (C.existsUnique_siteChartBox x).exists.choose

theorem retainedBoxAt_siteChart_spec (x : Site d) :
    C.retainedBoxAt x ∈ ownedGridBoxes (C.siteChart x) C.boxes C.priority ∧
      x ∈ (C.retainedBoxAt x).2.cells :=
  (C.existsUnique_siteChartBox x).exists.choose_spec

theorem retainedBoxAt_spec (x : Site d) :
    C.retainedBoxAt x ∈ C.retainedBoxes ∧ x ∈ (C.retainedBoxAt x).2.cells := by
  obtain ⟨⟨s, B⟩, hB, hxB⟩ := (C.existsUnique_retainedBox x).exists
  obtain ⟨hs, hsx⟩ := C.owner_near_of_retainedBox hB hxB
  have hlocal := (C.retainedBox_iff_mem_siteChart hs hsx B).mp hB
  have hEq := (C.existsUnique_siteChartBox x).unique (C.retainedBoxAt_siteChart_spec x) ⟨hlocal, hxB⟩
  rw [hEq]
  exact ⟨hB, hxB⟩

/-- The chosen retained box depends only on the marker boxes and priorities
in the three-radius site chart. -/
theorem retainedBoxAt_eq_of_local_agreement (D : BoundedMarkerBoxCover d) (x : Site d)
    (hradius : C.radius = D.radius)
    (hmarkers : ∀ s, CoordinateDistLE (3 * C.radius) s x → (s ∈ C.markers ↔ s ∈ D.markers))
    (hboxes : ∀ s ∈ C.markers, CoordinateDistLE (3 * C.radius) s x → C.boxes s = D.boxes s)
    (hpriority : ∀ s ∈ C.markers, CoordinateDistLE (3 * C.radius) s x → C.priority s = D.priority s) :
    C.retainedBoxAt x = D.retainedBoxAt x := by
  classical
  have hchart : C.siteChart x = D.siteChart x := by
    ext s
    rw [C.mem_siteChart, D.mem_siteChart, ← hradius]
    constructor <;> rintro ⟨hs, hnear⟩
    · exact ⟨(hmarkers s hnear).mp hs, hnear⟩
    · exact ⟨(hmarkers s hnear).mpr hs, hnear⟩
  obtain ⟨hsB, hxB⟩ := C.retainedBoxAt_siteChart_spec x
  let s := (C.retainedBoxAt x).1
  let B := (C.retainedBoxAt x).2
  have hB : (s, B) ∈ ownedGridBoxes (D.siteChart x) D.boxes D.priority := by
    have hdata := mem_ownedGridBoxes_iff_of_chart_data (chart := C.siteChart x)
      (boxes := C.boxes) (otherBoxes := D.boxes) (priority := C.priority) (otherPriority := D.priority)
      (fun t ht => hboxes t (C.mem_siteChart.mp ht).1 (C.mem_siteChart.mp ht).2)
      (fun t ht => hpriority t (C.mem_siteChart.mp ht).1 (C.mem_siteChart.mp ht).2) s B
    have h := hdata.mp hsB
    rwa [hchart] at h
  exact (D.existsUnique_siteChartBox x).unique ⟨hB, hxB⟩ (D.retainedBoxAt_siteChart_spec x)

/-- Translating the cover data translates the chosen owner and its grid box. -/
theorem retainedBoxAt_translate (D : BoundedMarkerBoxCover d) (g x : Site d)
    (hradius : C.radius = D.radius)
    (hmarkers : ∀ s, s ∈ C.markers ↔ g + s ∈ D.markers)
    (hboxes : ∀ s ∈ C.markers, D.boxes (g + s) = (C.boxes s).translate g)
    (hpriority : ∀ s ∈ C.markers, D.priority (g + s) = C.priority s) :
    D.retainedBoxAt (g + x) =
      (g + (C.retainedBoxAt x).1, (C.retainedBoxAt x).2.translate g) := by
  have hchart (t : Site d) : t ∈ C.siteChart x ↔ g + t ∈ D.siteChart (g + x) := by
    rw [C.mem_siteChart, D.mem_siteChart, ← hradius, ← hmarkers t, CoordinateDistLE.add_left_iff]
  have hboxes' (t : Site d) (ht : t ∈ C.siteChart x) :
      D.boxes (g + t) = (C.boxes t).translate g := hboxes t (C.mem_siteChart.mp ht).1
  have invChart (t : Site d) (ht : t ∈ D.siteChart (g + x)) : -g + t ∈ C.siteChart x := by
    apply (hchart (-g + t)).mpr
    rwa [show g + (-g + t) = t by abel]
  have invBoxes (t : Site d) (ht : t ∈ D.siteChart (g + x)) :
      C.boxes (-g + t) = (D.boxes t).translate (-g) := by
    have h := hboxes' (-g + t) (invChart t ht)
    rw [show g + (-g + t) = t by abel] at h
    rw [h, HalfOpenLatticeBox.translate_neg_cancel]
  obtain ⟨hmem, hx⟩ := C.retainedBoxAt_siteChart_spec x
  let s := (C.retainedBoxAt x).1
  let B := (C.retainedBoxAt x).2
  change (s, B) ∈ ownedGridBoxes (C.siteChart x) C.boxes C.priority at hmem
  have howner := owner_of_mem_ownedGridBox (cover := C.siteChart x) (boxes := C.boxes)
    (priority := C.priority) hmem hx
  obtain ⟨hs, hgrid, _⟩ := (mem_ownedGridBoxes (cover := C.siteChart x) (boxes := C.boxes)
    (priority := C.priority) (i := s) (B := B)).mp hmem
  have hs' := (hchart s).mp hs
  have hlevels (k : Fin d) (q : ℤ) :
      q ∈ interactingBoxLevels (C.siteChart x) C.boxes s k ↔
      g k + q ∈ interactingBoxLevels (D.siteChart (g + x)) D.boxes (g + s) k := by
    constructor
    · exact interactingBoxLevel_translate g (fun t => (hchart t).mp) hboxes' hs
    · intro hq
      have h := interactingBoxLevel_translate (-g) invChart invBoxes hs' hq
      rw [show -g + (g + s) = s by abel] at h
      simpa only [Pi.neg_apply, neg_add_cancel_left] using h
  have hgrid' : (B.translate g).IsGridCell
      (interactingBoxLevels (D.siteChart (g + x)) D.boxes (g + s)) := by
    intro k
    obtain ⟨hlo, hhi, hlt, hno⟩ := hgrid k
    change g k + B.lower k ∈ _ ∧ g k + B.upper k ∈ _ ∧
      g k + B.lower k < g k + B.upper k ∧
      ∀ q ∈ interactingBoxLevels (D.siteChart (g + x)) D.boxes (g + s) k,
        ¬ (g k + B.lower k < q ∧ q < g k + B.upper k)
    refine ⟨(hlevels k _).mp hlo, (hlevels k _).mp hhi, by omega, ?_⟩
    intro q hq hinside
    have hq' := (hlevels k (q - g k)).mpr (by rwa [show g k + (q - g k) = q by omega])
    exact hno _ hq' ⟨by omega, by omega⟩
  have hx' := (HalfOpenLatticeBox.mem_translate_iff g x B).mpr hx
  have hown' : BoxOwnsSite (D.siteChart (g + x)) D.boxes D.priority (g + s) (g + x) := by
    refine ⟨hs', ?_, ?_⟩
    · rw [hboxes' s hs]
      exact (HalfOpenLatticeBox.mem_translate_iff g x (C.boxes s)).mpr howner.2.1
    · intro v hv hxv
      obtain ⟨t, rfl⟩ : ∃ t : Site d, g + t = v := ⟨v - g, by abel⟩
      have ht := (hchart t).mpr hv
      rw [hpriority s (C.mem_siteChart.mp hs).1, hpriority t (C.mem_siteChart.mp ht).1]
      rw [hboxes' t ht] at hxv
      exact howner.2.2 t ht ((HalfOpenLatticeBox.mem_translate_iff g x (C.boxes t)).mp hxv)
  have hmem' : (g + s, B.translate g) ∈ ownedGridBoxes (D.siteChart (g + x)) D.boxes D.priority :=
    (mem_ownedGridBoxes (cover := D.siteChart (g + x)) (boxes := D.boxes)
      (priority := D.priority) (i := g + s) (B := B.translate g)).mpr ⟨hs', hgrid', g + x, hx', hown'⟩
  exact (D.existsUnique_siteChartBox (g + x)).unique (D.retainedBoxAt_siteChart_spec (g + x))
    ⟨hmem', hx'⟩

/-- Every retained endpoint is inherited from a marker no farther than
two radii from the owner. -/
theorem retainedLevel_donor {s : Site d} {B : HalfOpenLatticeBox d}
    (hB : (s, B) ∈ C.retainedBoxes) {k : Fin d} {q : ℤ}
    (hq : q = B.lower k ∨ q = B.upper k) :
    ∃ t ∈ C.markers, CoordinateDistLE (2 * C.radius) t s ∧
      (q = (C.boxes t).lower k ∨ q = (C.boxes t).upper k) := by
  obtain ⟨hs, hgrid, _⟩ := (mem_ownedGridBoxes (cover := C.ownerChart s) (boxes := C.boxes)
    (priority := C.priority) (i := s) (B := B)).mp ((C.mem_retainedBoxes (s := s) (B := B)).mp hB)
  have hlevel : q ∈ interactingBoxLevels (C.ownerChart s) C.boxes s k := by
    rcases hq with rfl | rfl
    · exact (hgrid k).1
    · exact (hgrid k).2.1
  obtain ⟨t, ht, _, hq'⟩ := interactingBoxLevel_source hs hlevel
  obtain ⟨htm, hts⟩ := C.mem_ownerChart.mp ht
  exact ⟨t, htm, hts, hq'⟩

theorem retainedLevel_donor_near_site {s x : Site d} {B : HalfOpenLatticeBox d}
    (hB : (s, B) ∈ C.retainedBoxes) (hx : x ∈ B.cells) {k : Fin d} {q : ℤ}
    (hq : q = B.lower k ∨ q = B.upper k) :
    ∃ t ∈ C.markers, CoordinateDistLE (3 * C.radius) t x ∧
      (q = (C.boxes t).lower k ∨ q = (C.boxes t).upper k) := by
  obtain ⟨t, ht, hts, hlevel⟩ := C.retainedLevel_donor hB hq
  have hsx := (C.owner_near_of_retainedBox hB hx).2
  exact ⟨t, ht, (hts.triangle hsx).mono (by omega), hlevel⟩

end BoundedMarkerBoxCover

end ContinuousRectangleTilings


