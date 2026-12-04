-- Prove2me | Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover
-- name    : RectangleTilingsAdjustedCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:17:33.642519+00:00
-- url     : https://prove2.me/theorems/85af9d29-937d-5fd6-8ea9-cebb70e4e131
-- title:
--   RectangleTilingsAdjustedCover

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Parameters and input coloring for the finite sequence of face adjustments.
Sites outside the marker set have no color. -/
structure FaceAdjustment (d : ℕ) where
  color : Site d → Option ℕ
  separation : ℕ
  radius : ℕ
  room : ℕ
  gap : ℕ

namespace FaceAdjustment

variable {d : ℕ} (A : FaceAdjustment d)

def markers : Set (Site d) := {s | ∃ k, A.color s = some k}

def baseFace (s : Site d) (i : Fin d) (upper : Bool) : ℤ :=
  if upper then s i + A.separation + 1 else s i - A.separation

noncomputable def earlierCenters (s : Site d) (k : ℕ) : Finset (Site d) := by
  classical
  exact ((latticeCube d A.radius).image fun g => s + g).filter fun t =>
    ∃ j, A.color t = some j ∧ j < k

theorem mem_earlierCenters {s t : Site d} {k : ℕ} :
    t ∈ A.earlierCenters s k ↔
      CoordinateDistLE A.radius t s ∧ ∃ j, A.color t = some j ∧ j < k := by
  classical
  unfold earlierCenters
  rw [Finset.mem_filter, coordinateDistLE_iff_sub_mem_cube]
  constructor
  · rintro ⟨hm, ht⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hm
    have he : s + g - s = g := by abel
    exact ⟨by rw [he]; exact hg, ht⟩
  · rintro ⟨hg, ht⟩
    exact ⟨Finset.mem_image.mpr ⟨t - s, hg, by abel⟩, ht⟩

noncomputable def earlierLevels (previous : Site d → Fin d → Bool → ℤ)
    (s : Site d) (k : ℕ) (i : Fin d) : Finset ℤ :=
  (A.earlierCenters s k).biUnion fun t => {previous t i false, previous t i true}

theorem earlierLevels_card_le (previous : Site d → Fin d → Bool → ℤ)
    (s : Site d) (k : ℕ) (i : Fin d) (K : ℕ)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1)) :
    (A.earlierLevels previous s k i).card ≤ 2 * (2 * K + 1) ^ d := by
  have hsub (t : Site d) (ht : t ∈ A.earlierCenters s k) : t ∈ A.markers := by
    obtain ⟨_, j, hj, _⟩ := (A.mem_earlierCenters.mp ht)
    exact ⟨j, hj⟩
  have hnear (t : Site d) (ht : t ∈ A.earlierCenters s k) :
      CoordinateDistLE (K * (A.separation + 1)) t s :=
    fun j => ((A.mem_earlierCenters.mp ht).1 j).trans (by exact_mod_cast hrad)
  have hcard := card_le_of_separated_in_cube (A.earlierCenters s k) s
    (fun u hu v hv hne => hsep u (hsub u hu) v (hsub v hv) hne) hnear
  have hl : (A.earlierLevels previous s k i).card ≤ (A.earlierCenters s k).card * 2 := by
    unfold earlierLevels
    apply Finset.card_biUnion_le_card_mul
    intro t _
    exact (Finset.card_insert_le _ _).trans (by simp)
  calc
    _ ≤ (A.earlierCenters s k).card * 2 := hl
    _ ≤ (2 * K + 1) ^ d * 2 := Nat.mul_le_mul_right 2 hcard
    _ = _ := Nat.mul_comm _ _

/-- Process one color at each stage, moving its faces outward past earlier
nearby levels. Each stage only reads the previous stages. -/
noncomputable def level (A : FaceAdjustment d) : ℕ → Site d → Fin d → Bool → ℤ
  | 0, s, i, upper => A.baseFace s i upper
  | n + 1, s, i, upper =>
    if A.color s = some n then
      movedFace upper (A.baseFace s i upper)
        (faceStep upper (A.baseFace s i upper) (A.earlierLevels (level A n) s n i)
          A.room A.gap)
    else level A n s i upper

theorem level_stable {s : Site d} {k : ℕ} (hc : A.color s = some k)
    (i : Fin d) (upper : Bool) {n : ℕ} (hk : k < n) :
    A.level n s i upper = A.level (k + 1) s i upper := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = k
    · subst n
      rfl
    · rw [level, if_neg (by rw [hc]; exact fun h => hn (Option.some.inj h).symm)]
      exact ih (by omega)

theorem level_displacement {s : Site d} {k n : ℕ} (hc : A.color s = some k)
    (hk : k < n) (i : Fin d) (upper : Bool) (K : ℕ)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1) :
    ∃ δ ≤ A.room, A.level n s i upper = movedFace upper (A.baseFace s i upper) δ := by
  let old := A.earlierLevels (A.level k) s k i
  have hcard := A.earlierLevels_card_le (A.level k) s k i K hsep hrad
  have hbudget' : old.card * (2 * A.gap + 1) < A.room + 1 :=
    (Nat.mul_le_mul_right _ hcard).trans_lt hbudget
  refine ⟨_, (faceStep_spec upper (A.baseFace s i upper) old A.room A.gap hbudget').1, ?_⟩
  rw [A.level_stable hc i upper hk, level, if_pos hc]

theorem levels_separated_of_earlier {s t : Site d} {ks kt n : ℕ}
    (hs : A.color s = some ks) (ht : A.color t = some kt) (htk : kt < ks) (hkn : ks < n)
    (hclose : CoordinateDistLE A.radius t s)
    (i : Fin d) (upper_s upper_t : Bool) (K : ℕ)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1) :
    (A.gap : ℤ) < |A.level n s i upper_s - A.level n t i upper_t| := by
  let old := A.earlierLevels (A.level ks) s ks i
  have hcard := A.earlierLevels_card_le (A.level ks) s ks i K hsep hrad
  have hbudget' : old.card * (2 * A.gap + 1) < A.room + 1 :=
    (Nat.mul_le_mul_right _ hcard).trans_lt hbudget
  have hmem : A.level ks t i upper_t ∈ old := by
    apply Finset.mem_biUnion.mpr
    refine ⟨t, A.mem_earlierCenters.mpr ⟨hclose, kt, ht, htk⟩, ?_⟩
    cases upper_t <;> simp
  have ht' : A.level n t i upper_t = A.level ks t i upper_t :=
    (A.level_stable ht i upper_t (by omega)).trans (A.level_stable ht i upper_t htk).symm
  rw [ht', A.level_stable hs i upper_s hkn, level, if_pos hs]
  exact (faceStep_spec upper_s (A.baseFace s i upper_s) old A.room A.gap hbudget').2 _ hmem

/-- After all colors have been processed, prior nearby faces are separated
by the prescribed gap. Equal colors on nearby distinct markers are excluded. -/
theorem levels_separated {s t : Site d} {ks kt n : ℕ}
    (hs : A.color s = some ks) (ht : A.color t = some kt)
    (hks : ks < n) (hkt : kt < n) (hdiff : ks ≠ kt)
    (hclose : CoordinateDistLE A.radius t s)
    (i : Fin d) (upper_s upper_t : Bool) (K : ℕ)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1) :
    (A.gap : ℤ) < |A.level n s i upper_s - A.level n t i upper_t| := by
  rcases lt_or_gt_of_ne hdiff with h | h
  · rw [abs_sub_comm]
    have hclose' : CoordinateDistLE A.radius s t := fun j => by
      rw [abs_sub_comm]
      exact hclose j
    exact A.levels_separated_of_earlier ht hs h hkt hclose' i upper_t upper_s K hsep hrad hbudget
  · exact A.levels_separated_of_earlier hs ht h hks hclose i upper_s upper_t K hsep hrad hbudget

theorem mem_earlierLevels (previous : Site d → Fin d → Bool → ℤ)
    {s : Site d} {k : ℕ} {i : Fin d} {z : ℤ} :
    z ∈ A.earlierLevels previous s k i ↔
      ∃ t ∈ A.earlierCenters s k, ∃ upper : Bool, previous t i upper = z := by
  rw [earlierLevels, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hz⟩
    rcases Finset.mem_insert.mp hz with hz | hz
    · exact ⟨t, ht, false, hz.symm⟩
    · exact ⟨t, ht, true, (Finset.mem_singleton.mp hz).symm⟩
  · rintro ⟨t, ht, upper, rfl⟩
    exact ⟨t, ht, by cases upper <;> simp⟩

/-- Translate the input coloring while leaving the numerical parameters fixed. -/
def translated (g : Site d) : FaceAdjustment d :=
  {A with color := ContinuousRectangleTilings.shift g A.color}

private theorem earlierCenters_translated (g s t : Site d) (k : ℕ) :
    t ∈ (A.translated g).earlierCenters s k ↔
      t - g ∈ A.earlierCenters (s - g) k := by
  rw [(A.translated g).mem_earlierCenters, A.mem_earlierCenters]
  have he : CoordinateDistLE A.radius t s ↔ CoordinateDistLE A.radius (t - g) (s - g) := by
    simp only [CoordinateDistLE, Pi.sub_apply]
    constructor <;> intro h i <;> simpa only [sub_sub_sub_cancel_right] using h i
  exact and_congr_left' he

private theorem earlierLevels_translated (g s : Site d) (k : ℕ) (i : Fin d)
    (prev prev' : Site d → Fin d → Bool → ℤ)
    (hprev : ∀ t j side, prev' t j side = prev (t - g) j side + g j) :
    (A.translated g).earlierLevels prev' s k i =
      (A.earlierLevels prev (s - g) k i).image (fun z => z + g i) := by
  ext z
  rw [(A.translated g).mem_earlierLevels, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, side, h⟩
    refine ⟨prev (t - g) i side, (A.mem_earlierLevels prev).mpr
      ⟨t - g, (A.earlierCenters_translated g s t k).mp ht, side, rfl⟩, ?_⟩
    rw [← hprev t i side]; exact h
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, side, hr⟩ := (A.mem_earlierLevels prev).mp hq
    refine ⟨t + g, (A.earlierCenters_translated g s (t + g) k).mpr
      (by simpa using ht), side, ?_⟩
    rw [hprev, add_sub_cancel_right, hr]

theorem level_translated (g : Site d) (n : ℕ) (s : Site d) (i : Fin d) (upper : Bool) :
    (A.translated g).level n s i upper = A.level n (s - g) i upper + g i := by
  have base (t : Site d) (j : Fin d) (side : Bool) :
      (A.translated g).baseFace t j side = A.baseFace (t - g) j side + g j := by
    cases side <;> simp [baseFace, translated] <;> omega
  induction n generalizing s i upper with
  | zero => exact base s i upper
  | succ n ih =>
    rw [level, level]
    by_cases hs : A.color (s - g) = some n
    · have hs' : (A.translated g).color s = some n := hs
      rw [if_pos hs', if_pos hs, base]
      have hlevels := A.earlierLevels_translated g s n i (A.level n)
        ((A.translated g).level n) (fun t j side => ih t j side)
      rw [hlevels]
      change movedFace upper (A.baseFace (s - g) i upper + g i)
        (faceStep upper (A.baseFace (s - g) i upper + g i)
          ((A.earlierLevels (A.level n) (s - g) n i).image (fun z => z + g i)) A.room A.gap) =
        movedFace upper (A.baseFace (s - g) i upper)
          (faceStep upper (A.baseFace (s - g) i upper)
            (A.earlierLevels (A.level n) (s - g) n i) A.room A.gap) + g i
      rw [faceStep_translate]
      cases upper <;> simp [movedFace] <;> omega
    · have hs' : (A.translated g).color s ≠ some n := hs
      rw [if_neg hs', if_neg hs]
      exact ih s i upper

theorem coordinateDistLE_triangle {a b c : Site d} {r q : ℕ}
    (hab : CoordinateDistLE r a b) (hbc : CoordinateDistLE q b c) :
    CoordinateDistLE (r + q) a c := by
  intro i
  have he : a i - c i = (a i - b i) + (b i - c i) := by omega
  rw [he, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hab i) (hbc i))

private theorem coordinateDistLE_mono {a b : Site d} {r q : ℕ}
    (hr : r ≤ q) (hab : CoordinateDistLE r a b) :
    CoordinateDistLE q a b :=
  fun i => (hab i).trans (by exact_mod_cast hr)

/-- After n stages the face at s only reads colors in the cube of radius
n times the neighbor radius about s. -/
theorem level_congr_color (newColor : Site d → Option ℕ) (n : ℕ) (s : Site d) (i : Fin d)
    (upper : Bool) (hagree : ∀ t, CoordinateDistLE (n * A.radius) t s →
      A.color t = newColor t) :
    A.level n s i upper = ({A with color := newColor} : FaceAdjustment d).level n s i upper := by
  let B : FaceAdjustment d := {A with color := newColor}
  change A.level n s i upper = B.level n s i upper
  induction n generalizing s i upper with
  | zero => rfl
  | succ n ih =>
    have hrad : A.radius ≤ (n + 1) * A.radius := by rw [Nat.succ_mul]; omega
    have hself : CoordinateDistLE A.radius s s := by
      intro j
      simp
    have hs := hagree s (coordinateDistLE_mono hrad hself)
    have hcent (t : Site d) : t ∈ A.earlierCenters s n ↔ t ∈ B.earlierCenters s n := by
      rw [A.mem_earlierCenters, B.mem_earlierCenters]
      change (_ ∧ _) ↔ (CoordinateDistLE A.radius t s ∧ ∃ j, newColor t = some j ∧ j < n)
      apply and_congr_right
      intro ht
      rw [hagree t (coordinateDistLE_mono hrad ht)]
    have hprev (t : Site d) (ht : t ∈ A.earlierCenters s n) (j : Fin d) (side : Bool) :
        A.level n t j side = B.level n t j side := by
      apply ih t j side
      intro u hu
      apply hagree u
      simpa only [Nat.succ_mul] using
        coordinateDistLE_triangle hu (A.mem_earlierCenters.mp ht).1
    have hh : A.earlierLevels (A.level n) s n i = B.earlierLevels (B.level n) s n i := by
      ext z
      rw [A.mem_earlierLevels, B.mem_earlierLevels]
      constructor
      · rintro ⟨t, ht, side, hz⟩
        exact ⟨t, (hcent t).mp ht, side, (hprev t ht i side).symm.trans hz⟩
      · rintro ⟨t, ht, side, hz⟩
        have ht' := (hcent t).mpr ht
        exact ⟨t, ht', side, (hprev t ht' i side).trans hz⟩
    rw [level, level]
    by_cases hc : A.color s = some n
    · have hc' : B.color s = some n := hs.symm.trans hc
      rw [if_pos hc, if_pos hc', hh]
      rfl
    · have hc' : B.color s ≠ some n := fun h => hc (hs.trans h)
      rw [if_neg hc, if_neg hc']
      apply ih s i upper
      intro t ht
      apply hagree t (coordinateDistLE_mono (by rw [Nat.succ_mul]; omega) ht)

end FaceAdjustment

end ContinuousRectangleTilings


