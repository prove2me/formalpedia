-- Prove2me | Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
-- name    : RectangleTilingsBoxSubdivision
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:34.155702+00:00
-- url     : https://prove2.me/theorems/3177b772-989a-54e7-bdf2-32ff0efc2d64
-- title:
--   RectangleTilingsBoxSubdivision

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Subdivision of a finite lattice box cover

For each original box the grid uses the endpoint levels of all intersecting
boxes. Each grid cell belongs to the least-priority box through any of its
sites. The construction can be applied to a finite chart of a larger cover.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Endpoint coordinates of a half-open lattice box. -/
@[ext] structure HalfOpenLatticeBox (d : ℕ) where
  lower : Site d
  upper : Site d

namespace HalfOpenLatticeBox

variable {d : ℕ}

def cells (B : HalfOpenLatticeBox d) : Set (Site d) :=
  {x | ∀ k, B.lower k ≤ x k ∧ x k < B.upper k}

/-- Each side lies between consecutive distinct levels of the coordinate grid. -/
def IsGridCell (B : HalfOpenLatticeBox d) (levels : Fin d → Finset ℤ) : Prop :=
  ∀ k, B.lower k ∈ levels k ∧ B.upper k ∈ levels k ∧ B.lower k < B.upper k ∧
    ∀ q ∈ levels k, ¬ (B.lower k < q ∧ q < B.upper k)

theorem exists_gridCell_containing (levels : Fin d → Finset ℤ) (x : Site d)
    (hbelow : ∀ k, ∃ q ∈ levels k, q ≤ x k) (habove : ∀ k, ∃ q ∈ levels k, x k < q) :
    ∃ B : HalfOpenLatticeBox d, B.IsGridCell levels ∧ x ∈ B.cells := by
  let below (k : Fin d) := (levels k).filter (fun q => q ≤ x k)
  let above (k : Fin d) := (levels k).filter (fun q => x k < q)
  have hbelow' (k : Fin d) : (below k).Nonempty := by
    obtain ⟨q, hq, hqx⟩ := hbelow k
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqx⟩⟩
  have habove' (k : Fin d) : (above k).Nonempty := by
    obtain ⟨q, hq, hxq⟩ := habove k
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hxq⟩⟩
  let B : HalfOpenLatticeBox d :=
    ⟨fun k => (below k).max' (hbelow' k), fun k => (above k).min' (habove' k)⟩
  have hlo (k : Fin d) : B.lower k ∈ levels k ∧ B.lower k ≤ x k :=
    Finset.mem_filter.mp (Finset.max'_mem (below k) (hbelow' k))
  have hhi (k : Fin d) : B.upper k ∈ levels k ∧ x k < B.upper k :=
    Finset.mem_filter.mp (Finset.min'_mem (above k) (habove' k))
  refine ⟨B, ?_, fun k => ⟨(hlo k).2, (hhi k).2⟩⟩
  intro k
  refine ⟨(hlo k).1, (hhi k).1, lt_of_le_of_lt (hlo k).2 (hhi k).2, ?_⟩
  intro q hq hinside
  by_cases hqx : q ≤ x k
  · have hqMax : q ≤ B.lower k := (below k).le_max' q (Finset.mem_filter.mpr ⟨hq, hqx⟩)
    exact (not_lt_of_ge hqMax) hinside.1
  · have hminQ : B.upper k ≤ q :=
      (above k).min'_le q (Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hqx⟩)
    exact (not_lt_of_ge hminQ) hinside.2

theorem IsGridCell.level_outside {B : HalfOpenLatticeBox d} {levels : Fin d → Finset ℤ}
    (hB : B.IsGridCell levels) {k : Fin d} {q : ℤ} (hq : q ∈ levels k) :
    q ≤ B.lower k ∨ B.upper k ≤ q := by
  have h := (hB k).2.2.2 q hq
  omega

/-- Membership of any box with endpoints on the grid is constant on a grid cell. -/
theorem IsGridCell.mem_box_iff {B C : HalfOpenLatticeBox d} {levels : Fin d → Finset ℤ}
    (hB : B.IsGridCell levels) (hC : ∀ k, C.lower k ∈ levels k ∧ C.upper k ∈ levels k)
    {x y : Site d} (hx : x ∈ B.cells) (hy : y ∈ B.cells) : x ∈ C.cells ↔ y ∈ C.cells := by
  have hlo (k : Fin d) : C.lower k ≤ x k ↔ C.lower k ≤ y k := by
    have hxk := hx k
    have hyk := hy k
    rcases hB.level_outside (hC k).1 with h | h <;> omega
  have hhi (k : Fin d) : x k < C.upper k ↔ y k < C.upper k := by
    have hxk := hx k
    have hyk := hy k
    rcases hB.level_outside (hC k).2 with h | h <;> omega
  exact ⟨fun h k => ⟨(hlo k).mp (h k).1, (hhi k).mp (h k).2⟩,
    fun h k => ⟨(hlo k).mpr (h k).1, (hhi k).mpr (h k).2⟩⟩

theorem IsGridCell.eq_of_common_site {B C : HalfOpenLatticeBox d}
    {levels : Fin d → Finset ℤ} (hB : B.IsGridCell levels) (hC : C.IsGridCell levels)
    {x : Site d} (hxB : x ∈ B.cells) (hxC : x ∈ C.cells) : B = C := by
  apply HalfOpenLatticeBox.ext <;> funext k
  · have h1 := hB.level_outside (hC k).1
    have h2 := hC.level_outside (hB k).1
    have hxBk := hxB k
    have hxCk := hxC k
    omega
  · have h1 := hB.level_outside (hC k).2.1
    have h2 := hC.level_outside (hB k).2.1
    have hxBk := hxB k
    have hxCk := hxC k
    omega

/-- The endpoint choices of a candidate box form a finite product. -/
private abbrev EndpointChoices (levels : Fin d → Finset ℤ) :=
  (k : Fin d) → ↥(levels k) × ↥(levels k)

private def boxOfChoices {levels : Fin d → Finset ℤ} (p : EndpointChoices levels) :
    HalfOpenLatticeBox d := ⟨fun k => (p k).1, fun k => (p k).2⟩

private noncomputable def endpointBoxes (levels : Fin d → Finset ℤ) :
    Finset (HalfOpenLatticeBox d) := by
  classical
  exact (Finset.univ : Finset (EndpointChoices levels)).image boxOfChoices

private theorem IsGridCell.mem_endpointBoxes {B : HalfOpenLatticeBox d}
    {levels : Fin d → Finset ℤ} (hB : B.IsGridCell levels) : B ∈ endpointBoxes levels := by
  classical
  unfold endpointBoxes
  let p : EndpointChoices levels := fun k =>
    (⟨B.lower k, (hB k).1⟩, ⟨B.upper k, (hB k).2.1⟩)
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, by cases B; rfl⟩

/-- The finite collection of boxes cut out by consecutive retained
levels. Its size is controlled by the number of levels. -/
noncomputable def latticeGridBoxes (levels : Fin d → Finset ℤ) :
    Finset (HalfOpenLatticeBox d) := by
  classical
  exact (endpointBoxes levels).filter (fun B => B.IsGridCell levels)

theorem mem_latticeGridBoxes {levels : Fin d → Finset ℤ} {B : HalfOpenLatticeBox d} :
    B ∈ latticeGridBoxes levels ↔ B.IsGridCell levels := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨h.mem_endpointBoxes, h⟩⟩

theorem latticeGridBoxes_card_le (levels : Fin d → Finset ℤ) (N : ℕ)
    (hN : ∀ j, (levels j).card ≤ N) :
    (latticeGridBoxes levels).card ≤ (N * N) ^ d := by
  classical
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_prod, Fintype.card_coe, EndpointChoices]
  calc
    _ ≤ ∏ _j : Fin d, (N * N) := Finset.prod_le_prod' fun j _ => Nat.mul_le_mul (hN j) (hN j)
    _ = _ := by simp

end HalfOpenLatticeBox

open HalfOpenLatticeBox

variable {d : ℕ} {ι : Type*}

/-- The grid inside box `i` uses its own levels and those of every box of the
finite chart meeting it. Levels outside its bounds are harmless. -/
noncomputable def interactingBoxLevels (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (i : ι) (k : Fin d) : Finset ℤ := by
  classical
  let nearby := cover.filter (fun j => ((boxes i).cells ∩ (boxes j).cells).Nonempty)
  exact insert ((boxes i).lower k) (insert ((boxes i).upper k)
    (nearby.biUnion fun j => {(boxes j).lower k, (boxes j).upper k}))

theorem own_endpoints_mem_interactingBoxLevels (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (i : ι) (k : Fin d) :
    (boxes i).lower k ∈ interactingBoxLevels cover boxes i k ∧
    (boxes i).upper k ∈ interactingBoxLevels cover boxes i k := by
  classical
  simp [interactingBoxLevels]

theorem endpoints_mem_interactingBoxLevels (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) {i j : ι} (hj : j ∈ cover)
    (hmeet : ((boxes i).cells ∩ (boxes j).cells).Nonempty) (k : Fin d) :
    (boxes j).lower k ∈ interactingBoxLevels cover boxes i k ∧
    (boxes j).upper k ∈ interactingBoxLevels cover boxes i k := by
  classical
  have hj' : j ∈ cover.filter (fun t => ((boxes i).cells ∩ (boxes t).cells).Nonempty) :=
    Finset.mem_filter.mpr ⟨hj, hmeet⟩
  constructor <;> unfold interactingBoxLevels
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j, hj', by simp⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j, hj', by simp⟩))

/-- Each coordinate level comes from the original box or a box meeting it. -/
theorem interactingBoxLevel_source {cover : Finset ι} {boxes : ι → HalfOpenLatticeBox d}
    {i : ι} (hi : i ∈ cover) {k : Fin d} {q : ℤ}
    (hq : q ∈ interactingBoxLevels cover boxes i k) :
    ∃ j ∈ cover, (j = i ∨ ((boxes i).cells ∩ (boxes j).cells).Nonempty) ∧
      (q = (boxes j).lower k ∨ q = (boxes j).upper k) := by
  classical
  unfold interactingBoxLevels at hq
  rcases Finset.mem_insert.mp hq with h | hq
  · exact ⟨i, hi, Or.inl rfl, Or.inl h⟩
  rcases Finset.mem_insert.mp hq with h | hq
  · exact ⟨i, hi, Or.inl rfl, Or.inr h⟩
  obtain ⟨j, hj, hlevels⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨hjc, hmeet⟩ := Finset.mem_filter.mp hj
  exact ⟨j, hjc, Or.inr hmeet, by simpa using hlevels⟩

/-- A site is assigned to a covering box of least priority. -/
def BoxOwnsSite (cover : Finset ι) (boxes : ι → HalfOpenLatticeBox d) (priority : ι → ℕ)
    (i : ι) (x : Site d) : Prop :=
  i ∈ cover ∧ x ∈ (boxes i).cells ∧ ∀ j ∈ cover, x ∈ (boxes j).cells → priority i ≤ priority j

theorem exists_boxOwner (cover : Finset ι) (boxes : ι → HalfOpenLatticeBox d)
    (priority : ι → ℕ) {x : Site d} (hx : ∃ i ∈ cover, x ∈ (boxes i).cells) :
    ∃ i, BoxOwnsSite cover boxes priority i x := by
  classical
  let candidates := cover.filter (fun i => x ∈ (boxes i).cells)
  have hne : candidates.Nonempty := by
    obtain ⟨i, hi, hix⟩ := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hix⟩⟩
  obtain ⟨i, hi, hleast⟩ := Finset.exists_min_image candidates priority hne
  obtain ⟨hic, hix⟩ := Finset.mem_filter.mp hi
  exact ⟨i, hic, hix, fun j hj hjx => hleast j (Finset.mem_filter.mpr ⟨hj, hjx⟩)⟩

theorem BoxOwnsSite.on_gridCell {cover : Finset ι} {boxes : ι → HalfOpenLatticeBox d}
    {priority : ι → ℕ} {i : ι} {B : HalfOpenLatticeBox d}
    (hB : B.IsGridCell (interactingBoxLevels cover boxes i))
    {x y : Site d} (hx : x ∈ B.cells) (hy : y ∈ B.cells)
    (howner : BoxOwnsSite cover boxes priority i x) : BoxOwnsSite cover boxes priority i y := by
  have hyi : y ∈ (boxes i).cells :=
    (hB.mem_box_iff (own_endpoints_mem_interactingBoxLevels cover boxes i) hx hy).mp howner.2.1
  refine ⟨howner.1, hyi, ?_⟩
  intro j hj hyj
  have hlevels := endpoints_mem_interactingBoxLevels cover boxes hj ⟨y, hyi, hyj⟩
  exact howner.2.2 j hj ((hB.mem_box_iff hlevels hx hy).mpr hyj)

/-- The finite subdivision retains each grid box with a site owned by its
original covering box. The original index remains attached to each cell. -/
noncomputable def ownedGridBoxes (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (priority : ι → ℕ) : Finset (ι × HalfOpenLatticeBox d) := by
  classical
  exact cover.biUnion fun i =>
    (((endpointBoxes (interactingBoxLevels cover boxes i)).filter
      (fun B => B.IsGridCell (interactingBoxLevels cover boxes i) ∧
        ∃ x ∈ B.cells, BoxOwnsSite cover boxes priority i x)).image (fun B => (i, B)))

theorem mem_ownedGridBoxes {cover : Finset ι} {boxes : ι → HalfOpenLatticeBox d}
    {priority : ι → ℕ} {i : ι} {B : HalfOpenLatticeBox d} :
    (i, B) ∈ ownedGridBoxes cover boxes priority ↔
      i ∈ cover ∧ B.IsGridCell (interactingBoxLevels cover boxes i) ∧
        ∃ x ∈ B.cells, BoxOwnsSite cover boxes priority i x := by
  classical
  unfold ownedGridBoxes
  constructor
  · intro h
    obtain ⟨j, hj, hpair⟩ := Finset.mem_biUnion.mp h
    obtain ⟨C, hC, hEq⟩ := Finset.mem_image.mp hpair
    cases hEq
    exact ⟨hj, (Finset.mem_filter.mp hC).2⟩
  · rintro ⟨hi, hB, howner⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hB.mem_endpointBoxes, hB, howner⟩, rfl⟩⟩

/-- Two charts give the same owned cells of `i` when they agree on `i`
and every box meeting it. -/
theorem mem_ownedGridBoxes_iff_of_matching_charts {cover other : Finset ι}
    {boxes : ι → HalfOpenLatticeBox d} {priority : ι → ℕ} {i : ι}
    (hi : i ∈ cover ↔ i ∈ other)
    (hmatch : ∀ j, ((boxes i).cells ∩ (boxes j).cells).Nonempty → (j ∈ cover ↔ j ∈ other))
    (B : HalfOpenLatticeBox d) :
    (i, B) ∈ ownedGridBoxes cover boxes priority ↔ (i, B) ∈ ownedGridBoxes other boxes priority := by
  classical
  have hfilter : cover.filter (fun j => ((boxes i).cells ∩ (boxes j).cells).Nonempty) =
      other.filter (fun j => ((boxes i).cells ∩ (boxes j).cells).Nonempty) := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(hmatch j h.2).mp h.1, h.2⟩, fun h => ⟨(hmatch j h.2).mpr h.1, h.2⟩⟩
  have hlevels : interactingBoxLevels cover boxes i = interactingBoxLevels other boxes i := by
    funext k
    simp only [interactingBoxLevels, hfilter]
  have howner (x : Site d) :
      BoxOwnsSite cover boxes priority i x ↔ BoxOwnsSite other boxes priority i x := by
    constructor
    · rintro ⟨hic, hx, hmin⟩
      refine ⟨hi.mp hic, hx, ?_⟩
      intro j hj hxj
      exact hmin j ((hmatch j ⟨x, hx, hxj⟩).mpr hj) hxj
    · rintro ⟨hic, hx, hmin⟩
      refine ⟨hi.mpr hic, hx, ?_⟩
      intro j hj hxj
      exact hmin j ((hmatch j ⟨x, hx, hxj⟩).mp hj) hxj
  simp only [mem_ownedGridBoxes, hi, hlevels, howner]

theorem owner_of_mem_ownedGridBox {cover : Finset ι} {boxes : ι → HalfOpenLatticeBox d}
    {priority : ι → ℕ} {i : ι} {B : HalfOpenLatticeBox d}
    (hB : (i, B) ∈ ownedGridBoxes cover boxes priority) {x : Site d} (hx : x ∈ B.cells) :
    BoxOwnsSite cover boxes priority i x := by
  obtain ⟨_, hgrid, y, hy, hOwner⟩ := mem_ownedGridBoxes.mp hB
  exact hOwner.on_gridCell hgrid hy hx

/-- Every covered site belongs to one and only one retained grid box, when
equal-priority boxes in the finite chart cannot overlap. -/
theorem existsUnique_ownedGridBox {cover : Finset ι} {boxes : ι → HalfOpenLatticeBox d}
    {priority : ι → ℕ}
    (hpriority : ∀ i ∈ cover, ∀ j ∈ cover, ((boxes i).cells ∩ (boxes j).cells).Nonempty →
      priority i = priority j → i = j)
    {x : Site d} (hx : ∃ i ∈ cover, x ∈ (boxes i).cells) :
    ∃! e : ι × HalfOpenLatticeBox d, e ∈ ownedGridBoxes cover boxes priority ∧ x ∈ e.2.cells := by
  obtain ⟨i, howner⟩ := exists_boxOwner cover boxes priority hx
  have hbelow (k : Fin d) : ∃ q ∈ interactingBoxLevels cover boxes i k, q ≤ x k :=
    ⟨(boxes i).lower k, (own_endpoints_mem_interactingBoxLevels cover boxes i k).1, (howner.2.1 k).1⟩
  have habove (k : Fin d) : ∃ q ∈ interactingBoxLevels cover boxes i k, x k < q :=
    ⟨(boxes i).upper k, (own_endpoints_mem_interactingBoxLevels cover boxes i k).2, (howner.2.1 k).2⟩
  obtain ⟨B, hgrid, hxB⟩ := exists_gridCell_containing _ _ hbelow habove
  refine ⟨(i, B), ⟨mem_ownedGridBoxes.mpr ⟨howner.1, hgrid, x, hxB, howner⟩, hxB⟩, ?_⟩
  rintro ⟨j, C⟩ ⟨hC, hxC⟩
  have howner' := owner_of_mem_ownedGridBox hC hxC
  have hij : j = i := hpriority j howner'.1 i howner.1 ⟨x, howner'.2.1, howner.2.1⟩
    (le_antisymm (howner'.2.2 i howner.1 howner.2.1) (howner.2.2 j howner'.1 howner'.2.1))
  subst j
  rw [hgrid.eq_of_common_site (mem_ownedGridBoxes.mp hC).2.1 hxB hxC]



/-- Each retained interval lies within the corresponding original interval. -/
theorem ownedGridBox_bounds {cover : Finset ι} {boxes : ι → HalfOpenLatticeBox d}
    {priority : ι → ℕ} {i : ι} {B : HalfOpenLatticeBox d}
    (hB : (i, B) ∈ ownedGridBoxes cover boxes priority) (k : Fin d) :
    (boxes i).lower k ≤ B.lower k ∧ B.upper k ≤ (boxes i).upper k := by
  obtain ⟨_, hgrid, x, hx, howner⟩ := mem_ownedGridBoxes.mp hB
  have hlevels := own_endpoints_mem_interactingBoxLevels cover boxes i k
  have hlo := hgrid.level_outside hlevels.1
  have hhi := hgrid.level_outside hlevels.2
  have hxb := hx k
  have hxi := howner.2.1 k
  omega

end ContinuousRectangleTilings


