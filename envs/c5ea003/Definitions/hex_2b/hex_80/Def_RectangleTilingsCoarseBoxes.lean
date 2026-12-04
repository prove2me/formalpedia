-- Prove2me | Definitions.hex_2b.hex_80.Def_RectangleTilingsCoarseBoxes
-- name    : RectangleTilingsCoarseBoxes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:26:38.59062+00:00
-- url     : https://prove2.me/theorems/2b802dc9-a2a1-5d04-8e6b-293f5f5b5953
-- title:
--   RectangleTilingsCoarseBoxes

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels

set_option autoImplicit false

namespace ContinuousRectangleTilings.FaceAdjustment

variable {d : ℕ} (A : FaceAdjustment d)

/-- The box of a marker after all retained colors have been processed. -/
noncomputable def box (colors : ℕ) (s : Site d) : HalfOpenLatticeBox d :=
  ⟨fun i => A.level colors s i false, fun i => A.level colors s i true⟩

theorem box_face_bounds {colors K : ℕ} {s : Site d} {k : ℕ}
    (hc : A.color s = some k) (hk : k < colors)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1)
    (i : Fin d) :
    s i - A.separation - A.room ≤ (A.box colors s).lower i ∧
    (A.box colors s).lower i ≤ s i - A.separation ∧
    s i + A.separation + 1 ≤ (A.box colors s).upper i ∧
    (A.box colors s).upper i ≤ s i + A.separation + 1 + A.room := by
  obtain ⟨dl, hdl, hl⟩ := A.level_displacement hc hk i false K hsep hrad hbudget
  obtain ⟨du, hdu, hu⟩ := A.level_displacement hc hk i true K hsep hrad hbudget
  change _ ≤ A.level colors s i false ∧ A.level colors s i false ≤ _ ∧
    _ ≤ A.level colors s i true ∧ A.level colors s i true ≤ _
  rw [hl, hu]
  simp only [movedFace, baseFace, Bool.false_eq_true, if_false, if_true]
  omega

theorem mem_box_of_near {colors K : ℕ} {s x : Site d} {k : ℕ}
    (hc : A.color s = some k) (hk : k < colors)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1)
    (hnear : CoordinateDistLE A.separation x s) :
    x ∈ (A.box colors s).cells := by
  intro i
  have h := A.box_face_bounds hc hk hsep hrad hbudget i
  have hx := abs_le.mp (hnear i)
  omega

theorem near_of_mem_box {colors K : ℕ} {s x : Site d} {k : ℕ}
    (hc : A.color s = some k) (hk : k < colors)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1)
    (hx : x ∈ (A.box colors s).cells) : CoordinateDistLE (A.separation + A.room) x s := by
  intro i
  have h := A.box_face_bounds hc hk hsep hrad hbudget i
  have hxi := hx i
  apply abs_le.mpr
  push_cast
  omega

theorem box_width_bounds {colors K : ℕ} {s : Site d} {k : ℕ}
    (hc : A.color s = some k) (hk : k < colors)
    (hsep : LatticeSeparated A.separation A.markers)
    (hrad : A.radius ≤ K * (A.separation + 1))
    (hbudget : (2 * (2 * K + 1) ^ d) * (2 * A.gap + 1) < A.room + 1)
    (i : Fin d) : 2 * (A.separation : ℤ) + 1 ≤ (A.box colors s).upper i - (A.box colors s).lower i ∧
      (A.box colors s).upper i - (A.box colors s).lower i ≤ 2 * (A.separation : ℤ) + 1 + 2 * A.room := by
  have h := A.box_face_bounds hc hk hsep hrad hbudget i
  omega

theorem box_translated (g : Site d) (colors : ℕ) (s : Site d) :
    ((A.translated g).box colors s).lower = (A.box colors (s - g)).lower + g ∧
    ((A.translated g).box colors s).upper = (A.box colors (s - g)).upper + g := by
  exact ⟨funext fun i => A.level_translated g colors s i false,
    funext fun i => A.level_translated g colors s i true⟩

theorem box_congr_color (newColor : Site d → Option ℕ) (colors : ℕ) (s : Site d)
    (hagree : ∀ t, CoordinateDistLE (colors * A.radius) t s → A.color t = newColor t) :
    A.box colors s = ({A with color := newColor} : FaceAdjustment d).box colors s := by
  apply HalfOpenLatticeBox.ext <;> funext i
  · exact A.level_congr_color newColor colors s i false hagree
  · exact A.level_congr_color newColor colors s i true hagree

end ContinuousRectangleTilings.FaceAdjustment


