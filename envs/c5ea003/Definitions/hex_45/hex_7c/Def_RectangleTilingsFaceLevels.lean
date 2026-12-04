-- Prove2me | Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels
-- name    : RectangleTilingsFaceLevels
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:07:00.744473+00:00
-- url     : https://prove2.me/theorems/457cdd6e-6a85-55b3-a0b8-64d34ae7296b
-- title:
--   RectangleTilingsFaceLevels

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
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A radius of K times the separation scale contains at most (2K+1)^d
separated points, independently of the scale. -/
theorem card_le_of_separated_in_cube {d R K : ℕ} (S : Finset (Site d)) (center : Site d)
    (hsep : LatticeSeparated R (S : Set (Site d)))
    (hnear : ∀ u ∈ S, CoordinateDistLE (K * (R + 1)) u center) :
    S.card ≤ (2 * K + 1) ^ d := by
  let width : ℤ := (R : ℤ) + 1
  let relative (u : Site d) (i : Fin d) : ℤ :=
    u i - center i + (K : ℤ) * width
  let bucket (u : Site d) : Site d := fun i => relative u i / width
  let grid : Finset (Site d) := Fintype.piFinset (fun _ : Fin d => Finset.Icc 0 (2 * (K : ℤ)))
  have width_pos : 0 < width := by dsimp [width]; omega
  have hmaps : Set.MapsTo bucket (S : Set (Site d)) (grid : Set (Site d)) := by
    intro u hu
    change bucket u ∈ grid
    rw [show grid = Fintype.piFinset (fun _ : Fin d => Finset.Icc 0 (2 * (K : ℤ))) from rfl,
      Fintype.mem_piFinset]
    intro i
    have hb := abs_le.mp (hnear u hu i)
    push_cast at hb
    have hb' : -((K : ℤ) * width) ≤ u i - center i ∧
        u i - center i ≤ (K : ℤ) * width := hb
    have hlow : 0 ≤ relative u i := by
      dsimp [relative]
      linarith [hb'.1]
    have hhigh : relative u i ≤ (2 * (K : ℤ)) * width := by
      dsimp [relative]
      linarith [hb'.2]
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ediv_nonneg hlow width_pos.le,
      (Int.ediv_le_iff_le_mul width_pos).mpr (by linarith)⟩
  have hinj : (S : Set (Site d)).InjOn bucket := by
    intro u hu v hv huv
    by_contra hne
    apply hsep u hu v hv hne
    intro i
    have he : relative u i / width = relative v i / width := congrFun huv i
    have eu := Int.emod_add_mul_ediv (relative u i) width
    have ev := Int.emod_add_mul_ediv (relative v i) width
    have heu := Int.emod_nonneg (relative u i) (ne_of_gt width_pos)
    have hev := Int.emod_nonneg (relative v i) (ne_of_gt width_pos)
    have hlu := Int.emod_lt_of_pos (relative u i) width_pos
    have hlv := Int.emod_lt_of_pos (relative v i) width_pos
    rw [he] at eu
    have hsub : u i - v i = relative u i % width - relative v i % width := by
      change relative u i % width + width * (relative v i / width) = relative u i at eu
      change relative v i % width + width * (relative v i / width) = relative v i at ev
      have hd : relative u i - relative v i = u i - v i := by dsimp [relative]; omega
      omega
    apply abs_le.mpr
    dsimp [width] at *
    omega
  have hcard := Finset.card_le_card_of_injOn bucket hmaps hinj
  have hg : grid.card = (2 * K + 1) ^ d := by
    have hint : (Finset.Icc (0 : ℤ) (2 * (K : ℤ))).card = 2 * K + 1 := by
      rw [Int.card_Icc]
      omega
    simp [grid, Fintype.card_piFinset, hint]
  exact hcard.trans_eq hg

/-- Integer coordinates within the prohibited distance of a previously chosen level. -/
noncomputable def prohibitedLevels (levels : Finset ℤ) (gap : ℕ) : Finset ℤ :=
  levels.biUnion fun z => Finset.Icc (z - gap) (z + gap)

theorem mem_prohibitedLevels {levels : Finset ℤ} {gap : ℕ} {z : ℤ} :
    z ∈ prohibitedLevels levels gap ↔ ∃ a ∈ levels, |z - a| ≤ (gap : ℤ) := by
  simp only [prohibitedLevels, Finset.mem_biUnion, Finset.mem_Icc, abs_le]
  constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, by omega⟩

theorem card_prohibitedLevels_le (levels : Finset ℤ) (gap : ℕ) :
    (prohibitedLevels levels gap).card ≤ levels.card * (2 * gap + 1) := by
  apply Finset.card_biUnion_le_card_mul
  intro z _
  rw [Int.card_Icc]
  omega

theorem exists_face_level (levels : Finset ℤ) (base : ℤ) (room gap : ℕ)
    (hroom : levels.card * (2 * gap + 1) < room + 1) :
    ∃ z ∈ Finset.Icc base (base + room), ∀ a ∈ levels, (gap : ℤ) < |z - a| := by
  have hinterval : (Finset.Icc base (base + room)).card = room + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : (prohibitedLevels levels gap).card < (Finset.Icc base (base + room)).card :=
    (card_prohibitedLevels_le levels gap).trans_lt (hinterval ▸ hroom)
  obtain ⟨z, hz, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨z, hz, fun a ha => lt_of_not_ge fun h =>
    hout (mem_prohibitedLevels.mpr ⟨a, ha, h⟩)⟩

/-- Outward movement by a nonnegative integer, with the upper face moving right. -/
def movedFace (upper : Bool) (base : ℤ) (step : ℕ) : ℤ :=
  if upper then base + step else base - step

def permittedFaceSteps (upper : Bool) (base : ℤ) (levels : Finset ℤ)
    (room gap : ℕ) : Finset ℕ :=
  (Finset.range (room + 1)).filter fun n =>
    ∀ z ∈ levels, (gap : ℤ) < |movedFace upper base n - z|

theorem permittedFaceSteps_nonempty (upper : Bool) (base : ℤ) (levels : Finset ℤ)
    (room gap : ℕ) (hroom : levels.card * (2 * gap + 1) < room + 1) :
    (permittedFaceSteps upper base levels room gap).Nonempty := by
  cases upper
  · obtain ⟨z, hz, h⟩ := exists_face_level levels (base - room) room gap hroom
    have hz' := Finset.mem_Icc.mp hz
    let n := (base - z).toNat
    have hn : (n : ℤ) = base - z := Int.toNat_of_nonneg (by omega)
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    intro a ha
    have he : movedFace false base n = z := by simp [movedFace, hn]
    rw [he]
    exact h a ha
  · obtain ⟨z, hz, h⟩ := exists_face_level levels base room gap hroom
    have hz' := Finset.mem_Icc.mp hz
    let n := (z - base).toNat
    have hn : (n : ℤ) = z - base := Int.toNat_of_nonneg (by omega)
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    intro a ha
    have he : movedFace true base n = z := by simp [movedFace, hn]
    rw [he]
    exact h a ha

/-- Choose the least suitable outward displacement. The default is used only
when the finite cardinality bound fails to guarantee a permitted step. -/
def faceStep (upper : Bool) (base : ℤ) (levels : Finset ℤ) (room gap : ℕ) : ℕ :=
  if h : (permittedFaceSteps upper base levels room gap).Nonempty then
    (permittedFaceSteps upper base levels room gap).min' h
  else 0

theorem faceStep_spec (upper : Bool) (base : ℤ) (levels : Finset ℤ) (room gap : ℕ)
    (hroom : levels.card * (2 * gap + 1) < room + 1) :
    faceStep upper base levels room gap ≤ room ∧
    ∀ a ∈ levels, (gap : ℤ) <
      |movedFace upper base (faceStep upper base levels room gap) - a| := by
  have hne := permittedFaceSteps_nonempty upper base levels room gap hroom
  have hmem : faceStep upper base levels room gap ∈ permittedFaceSteps upper base levels room gap := by
    simp only [faceStep, dif_pos hne]
    exact Finset.min'_mem _ _
  exact ⟨by have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; omega,
    (Finset.mem_filter.mp hmem).2⟩

theorem permittedFaceSteps_translate (upper : Bool) (base shift : ℤ) (levels : Finset ℤ)
    (room gap : ℕ) :
    permittedFaceSteps upper (base + shift) (levels.image fun x => x + shift) room gap =
      permittedFaceSteps upper base levels room gap := by
  have hmove (n : ℕ) : movedFace upper (base + shift) n = movedFace upper base n + shift := by
    cases upper <;> simp [movedFace] <;> omega
  ext n
  simp only [permittedFaceSteps, Finset.mem_filter, hmove, Finset.forall_mem_image, add_sub_add_right_eq_sub]

theorem faceStep_translate (upper : Bool) (base shift : ℤ) (levels : Finset ℤ)
    (room gap : ℕ) :
    faceStep upper (base + shift) (levels.image fun x => x + shift) room gap =
      faceStep upper base levels room gap := by
  unfold faceStep
  rw [permittedFaceSteps_translate]

end ContinuousRectangleTilings


