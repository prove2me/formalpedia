-- Prove2me | Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
-- name    : RectangleTilingsSubdivision
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:35.251662+00:00
-- url     : https://prove2.me/theorems/51376e63-4ae5-5dd7-b690-126711c9d358
-- title:
--   RectangleTilingsSubdivision

import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A substitution that replaces each tile by a tiling of that tile with smaller boxes. -/
structure TileRefinement {d : ℕ} (P Q : Finset (Box d)) where
  label : TileLabel P → TileLabel Q
  liftOffset : (l : TileLabel P) → Offset (label l).tile.val → Offset l.tile.val
  displacement : ∀ (l : TileLabel P) (v : Offset (label l).tile.val),
    offsetVector (liftOffset l v) =
      offsetVector l.offset - offsetVector (label l).offset + offsetVector v
  agreement : ∀ (l : TileLabel P) (v : Offset (label l).tile.val),
    label ⟨l.tile, liftOffset l v⟩ = ⟨(label l).tile, v⟩

namespace TileRefinement

variable {d : ℕ} {P Q : Finset (Box d)} (f : TileRefinement P Q)

/-- Apply the same local substitution at each site of a tiling. -/
def mapTiling (x : TilingSpace P) : TilingSpace Q := by
  refine ⟨fun u => f.label (x.val u), ?_⟩
  intro u v
  let l := x.val u
  change f.label (x.val (u - offsetVector (f.label l).offset + offsetVector v)) =
    ⟨(f.label l).tile, v⟩
  calc
    _ = f.label (x.val (u - offsetVector l.offset + offsetVector (f.liftOffset l v))) :=
      congrArg (fun w => f.label (x.val w)) (by rw [f.displacement]; abel)
    _ = f.label ⟨l.tile, f.liftOffset l v⟩ :=
      congrArg f.label (x.property u (f.liftOffset l v))
    _ = _ := f.agreement l v







end TileRefinement

/-- A bar of length n has unit length in every other coordinate. -/
def axisBar {d : ℕ} (i : Fin d) (n : ℕ+) : Box d :=
  fun j => if j = i then n else 1

@[simp] theorem axisBar_same {d : ℕ} (i : Fin d) (n : ℕ+) : axisBar i n i = n := by
  simp [axisBar]

@[simp] theorem axisBar_other {d : ℕ} {i j : Fin d} (h : j ≠ i) (n : ℕ+) :
    axisBar i n j = 1 := by
  simp [axisBar, h]

private theorem barSegment_lt {m n a v : ℕ} (hn : 0 < n) (hdiv : n ∣ m)
    (ha : a < m) (hv : v < n) : a / n * n + v < m := by
  obtain ⟨k, rfl⟩ := hdiv
  have hq : a / n < k := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ha)
  calc
    a / n * n + v < (a / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hv _
    _ ≤ k * n := Nat.mul_le_mul_right n hq
    _ = n * k := Nat.mul_comm _ _

private def barOffset {d : ℕ} {R : Box d} (i : Fin d) (n : ℕ+) (o : Offset R) :
    Offset (axisBar i n) :=
  fun j => if h : j = i then
    ⟨(o j).val % (n : ℕ), by simpa [axisBar, h] using Nat.mod_lt (o j).val n.pos⟩
  else
    ⟨0, (axisBar i n j).pos⟩

private def liftBarOffset {d : ℕ} {R : Box d} (i : Fin d) (n : ℕ+)
    (hdiv : (n : ℕ) ∣ (R i : ℕ)) (o : Offset R) (v : Offset (axisBar i n)) :
    Offset R :=
  fun j => if h : j = i then
    ⟨(o j).val / (n : ℕ) * (n : ℕ) + (v j).val, by
      subst j
      exact barSegment_lt n.pos hdiv (o i).isLt (by simpa using (v i).isLt)⟩
  else o j

private theorem offset_on_unit_side {d : ℕ} {R : Box d} (o : Offset R)
    (i : Fin d) (h : R i = 1) : (o i).val = 0 := by
  have hlt : (o i).val < 1 := by
    simpa only [h] using (o i).isLt
  omega

private theorem liftBarOffset_displacement {d : ℕ} {R : Box d} (i : Fin d) (n : ℕ+)
    (hdiv : (n : ℕ) ∣ (R i : ℕ)) (o : Offset R) (v : Offset (axisBar i n)) :
    offsetVector (liftBarOffset i n hdiv o v) =
      offsetVector o - offsetVector (barOffset i n o) + offsetVector v := by
  funext j
  by_cases h : j = i
  · subst j
    have hdivmod := congrArg (fun a : ℕ => (a : ℤ)) (Nat.div_add_mod (o i).val (n : ℕ))
    simp only [offsetVector, Pi.add_apply, Pi.sub_apply, liftBarOffset, barOffset]
    push_cast at hdivmod ⊢
    rw [mul_comm] at hdivmod
    omega
  · have hv := offset_on_unit_side v j (axisBar_other h n)
    simp [offsetVector, liftBarOffset, barOffset, h, hv]

private theorem barOffset_liftBarOffset {d : ℕ} {R : Box d} (i : Fin d) (n : ℕ+)
    (hdiv : (n : ℕ) ∣ (R i : ℕ)) (o : Offset R) (v : Offset (axisBar i n)) :
    barOffset i n (liftBarOffset i n hdiv o v) = v := by
  funext j
  apply Fin.ext
  by_cases h : j = i
  · subst j
    have hv : (v i).val < (n : ℕ) := by simpa using (v i).isLt
    simp [barOffset, liftBarOffset, Nat.mod_eq_of_lt hv]
  · have hv := offset_on_unit_side v j (axisBar_other h n)
    simp [barOffset, h, hv]

/-- Subdivide every box along a chosen divisible axis. The choice depends on its type. -/
def barRefinement {d : ℕ} {P Q : Finset (Box d)}
    (axis : ↥P → Fin d) (length : ↥P → ℕ+)
    (hQ : ∀ R, axisBar (axis R) (length R) ∈ Q)
    (hdiv : ∀ R, (length R : ℕ) ∣ (R.val (axis R) : ℕ)) : TileRefinement P Q where
  label l := ⟨⟨axisBar (axis l.tile) (length l.tile), hQ l.tile⟩,
    barOffset (axis l.tile) (length l.tile) l.offset⟩
  liftOffset l := liftBarOffset (axis l.tile) (length l.tile) (hdiv l.tile) l.offset
  displacement l := liftBarOffset_displacement (axis l.tile) (length l.tile)
    (hdiv l.tile) l.offset
  agreement l v := by
    simp [barOffset_liftBarOffset]



end ContinuousRectangleTilings


