-- Prove2me | Definitions.hex_17.hex_76.Def_RectangleTilingsRegulatedCover
-- name    : RectangleTilingsRegulatedCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:34:22.916004+00:00
-- url     : https://prove2.me/theorems/177696b1-b3e7-58e7-a3a7-113823b79f66
-- title:
--   RectangleTilingsRegulatedCover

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
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_2b.hex_80.Def_RectangleTilingsCoarseBoxes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

set_option autoImplicit false

namespace ContinuousRectangleTilings.FaceAdjustment

variable {d : ℕ} (A : FaceAdjustment d)

def coverRadius : ℕ := A.separation + A.room

def priority (s : Site d) : ℕ := (A.color s).getD 0

/-- The conditions used to apply the finite face construction to all marker
boxes of a given orbit. -/
structure Ready (colors K : ℕ) : Prop where
  color_bound : ∀ s k, A.color s = some k → k < colors
  separated : LatticeSeparated A.separation A.markers
  syndetic : LatticeSyndetic A.separation A.markers
  radius_le : A.radius ≤ K * (A.separation + 1)
  enough_room : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1
  close_enough : 2 * A.coverRadius ≤ A.radius
  color_proper : ∀ s t k, A.color s = some k → A.color t = some k →
    CoordinateDistLE A.radius t s → s = t

variable {A}

/-- An adjusted marker cover satisfies the hypotheses of the locally finite
subdivision construction. -/
noncomputable def Ready.cover {colors K : ℕ} (h : A.Ready colors K) : BoundedMarkerBoxCover d where
  markers := A.markers
  boxes := A.box colors
  priority := A.priority
  radius := A.coverRadius
  covers x := by
    obtain ⟨s, hs, hxs⟩ := h.syndetic x
    obtain ⟨k, hk⟩ := hs
    exact ⟨s, ⟨k, hk⟩, A.mem_box_of_near hk (h.color_bound s k hk) h.separated
      h.radius_le h.enough_room hxs.symm⟩
  within_radius s hs x hx := by
    obtain ⟨k, hk⟩ := hs
    exact A.near_of_mem_box hk (h.color_bound s k hk) h.separated h.radius_le h.enough_room hx
  priority_unique s hs t ht hoverlap heq := by
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    obtain ⟨x, hxs, hxt⟩ := hoverlap
    have hij : i = j := by simpa [priority, hi, hj] using heq
    subst j
    have hnear_s := A.near_of_mem_box hi (h.color_bound s i hi) h.separated h.radius_le
      h.enough_room hxs
    have hnear_t := A.near_of_mem_box hj (h.color_bound t i hj) h.separated h.radius_le
      h.enough_room hxt
    exact h.color_proper s t i hi hj ((hnear_t.symm.triangle hnear_s).mono
      (by simpa [coverRadius, two_mul] using h.close_enough))

/-- A retained cell is contained in a marker box of bounded width. -/
theorem Ready.retained_width_upper {colors K : ℕ} (h : A.Ready colors K)
    {s : Site d} {B : HalfOpenLatticeBox d} (hB : (s, B) ∈ h.cover.retainedBoxes) (i : Fin d) :
    B.upper i - B.lower i ≤ 2 * (A.separation : ℤ) + 1 + 2 * A.room := by
  have hmem := h.cover.mem_retainedBoxes.mp hB
  have hs : s ∈ A.markers := (h.cover.mem_ownerChart.mp (mem_ownedGridBoxes.mp hmem).1).1
  obtain ⟨k, hk⟩ := hs
  have hb := A.box_width_bounds hk (h.color_bound s k hk) h.separated h.radius_le h.enough_room i
  have ht := ownedGridBox_bounds hmem i
  change (A.box colors s).lower i ≤ B.lower i ∧ B.upper i ≤ (A.box colors s).upper i at ht
  omega

/-- Distinct supporting levels inherited from nearby marker boxes are
separated. This uses the adjusted faces, including the two opposite faces of
a single donor. -/
theorem Ready.donor_levels_separated {colors K : ℕ} (h : A.Ready colors K)
    {s t : Site d} (hs : s ∈ A.markers) (ht : t ∈ A.markers)
    (hneighborhood : CoordinateDistLE A.radius t s)
    (hgap : A.gap < 2 * A.separation + 1)
    {i : Fin d} {a b : ℤ}
    (ha : a = (A.box colors s).lower i ∨ a = (A.box colors s).upper i)
    (hb : b = (A.box colors t).lower i ∨ b = (A.box colors t).upper i)
    (hab : a ≠ b) : (A.gap : ℤ) < |a - b| := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  by_cases hst : s = t
  · subst t
    have hw := (A.box_width_bounds hk (h.color_bound s k hk) h.separated h.radius_le
      h.enough_room i).1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rw [abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
    · exact (hab rfl).elim
  · have hkl : k ≠ l := by
      intro he
      subst l
      exact hst (h.color_proper s t k hk hl hneighborhood)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact A.levels_separated hk hl (h.color_bound s k hk) (h.color_bound t l hl) hkl
        hneighborhood i false false K h.separated h.radius_le h.enough_room
    · exact A.levels_separated hk hl (h.color_bound s k hk) (h.color_bound t l hl) hkl
        hneighborhood i false true K h.separated h.radius_le h.enough_room
    · exact A.levels_separated hk hl (h.color_bound s k hk) (h.color_bound t l hl) hkl
        hneighborhood i true false K h.separated h.radius_le h.enough_room
    · exact A.levels_separated hk hl (h.color_bound s k hk) (h.color_bound t l hl) hkl
        hneighborhood i true true K h.separated h.radius_le h.enough_room

theorem Ready.retained_levels_separated {colors K distance : ℕ} (h : A.Ready colors K)
    (hnear : 6 * A.coverRadius + distance ≤ A.radius)
    (hgap : A.gap < 2 * A.separation + 1)
    {s t x y : Site d} {B C : HalfOpenLatticeBox d}
    (hB : (s, B) ∈ h.cover.retainedBoxes) (hC : (t, C) ∈ h.cover.retainedBoxes)
    (hx : x ∈ B.cells) (hy : y ∈ C.cells) (hxy : CoordinateDistLE distance y x)
    {i : Fin d} {a b : ℤ} (ha : a = B.lower i ∨ a = B.upper i)
    (hb : b = C.lower i ∨ b = C.upper i) (hab : a ≠ b) :
    (A.gap : ℤ) < |a - b| := by
  obtain ⟨v, hv, hvx, ha'⟩ := h.cover.retainedLevel_donor_near_site hB hx ha
  obtain ⟨w, hw, hwy, hb'⟩ := h.cover.retainedLevel_donor_near_site hC hy hb
  have hwv : CoordinateDistLE A.radius w v :=
    ((hwy.triangle hxy).triangle hvx.symm).mono (by
      change 3 * A.coverRadius + distance + 3 * A.coverRadius ≤ A.radius
      omega)
  exact h.donor_levels_separated hv hw hwv hgap ha' hb' hab

theorem Ready.retained_width_lower {colors K : ℕ} (h : A.Ready colors K)
    (hnear : 6 * A.coverRadius ≤ A.radius)
    (hgap : A.gap < 2 * A.separation + 1)
    {s x : Site d} {B : HalfOpenLatticeBox d} (hB : (s, B) ∈ h.cover.retainedBoxes)
    (hx : x ∈ B.cells) (i : Fin d) : (A.gap : ℤ) < B.upper i - B.lower i := by
  have hwidth : 0 < B.upper i - B.lower i := by
    have hxi := hx i
    omega
  have he := h.retained_levels_separated (distance := 0) (by simpa using hnear) hgap hB hB
    hx hx (CoordinateDistLE.refl 0 x) (Or.inr rfl) (Or.inl rfl) (by omega : B.upper i ≠ B.lower i)
  rwa [abs_of_pos hwidth] at he

end ContinuousRectangleTilings.FaceAdjustment


