-- Prove2me | Definitions.hex_c6.hex_c5.Def_Tile_Geometry_Position
-- name    : Tile_Geometry_Position
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-13T02:00:03.06495+00:00
-- url     : https://prove2.me/theorems/c6c5a81a-cba6-4068-bcd4-20af66ef1595
-- title:
--   Integer lattice positions and translations
-- statement:
--   # Integer lattice positions and translations
--
--   The aTAM places tiles at points of `ℤᵈ` (Meunier et al., Section 2.2,
--   paper pp. 8–9). We represent a point as an integer-valued function on the
--   finite coordinate type `Fin d`. This single carrier supports both dimensions
--   used by the paper and makes coordinatewise algebra available from Lean's
--   function instances.
--
--   Translation is deliberately the only primitive geometric action in this
--   module. Adjacency, paths, configurations, windows, and blocks will receive
--   their translation laws from this operation rather than from diagram-specific
--   assumptions.
--
--   **Formalization Note** Verbatim module `Tile.Geometry.Position` of the tile formalization (repository commit `e107be34`, branch codex-c7-integration), ported to the platform environment; project imports point at the sibling definition bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/e107be345cc7fb3ed5d6e9d5399b0d9553ec907a/Tile/Geometry/Position.lean

import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Integer lattice positions and translations

The aTAM places tiles at points of `ℤᵈ` (Meunier et al., Section 2.2,
paper pp. 8–9). We represent a point as an integer-valued function on the
finite coordinate type `Fin d`. This single carrier supports both dimensions
used by the paper and makes coordinatewise algebra available from Lean's
function instances.

Translation is deliberately the only primitive geometric action in this
module. Adjacency, paths, configurations, windows, and blocks will receive
their translation laws from this operation rather than from diagram-specific
assumptions.
-/

namespace Tile
namespace Geometry

/-- A point of the `d`-dimensional integer lattice `ℤᵈ`. -/
abbrev Position (d : ℕ) := Fin d → ℤ

/-- The lattice origin. -/
def Position.origin {d : ℕ} : Position d := 0

/-- Translate a lattice point by an integer displacement. -/
def Position.translate {d : ℕ} (v p : Position d) : Position d := v + p

@[simp]
theorem Position.origin_apply {d : ℕ} (i : Fin d) :
    (Position.origin : Position d) i = 0 := rfl

@[simp]
theorem Position.translate_apply {d : ℕ} (v p : Position d) (i : Fin d) :
    Position.translate v p i = v i + p i := rfl

@[simp]
theorem Position.translate_origin {d : ℕ} (v : Position d) :
    Position.translate v Position.origin = v := by
  ext i
  simp [Position.translate, Position.origin]

@[simp]
theorem Position.origin_translate {d : ℕ} (p : Position d) :
    Position.translate Position.origin p = p := by
  ext i
  simp [Position.translate, Position.origin]

/-- Successive translations add their displacement vectors. -/
theorem Position.translate_translate {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate (u + v) p := by
  ext i
  exact (add_assoc (u i) (v i) (p i)).symm

/-- Lattice translations commute because displacement addition is commutative. -/
theorem Position.translate_commute {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate v (Position.translate u p) := by
  ext i
  simp only [Position.translate_apply]
  ac_rfl

@[simp]
theorem Position.translate_neg {d : ℕ} (v p : Position d) :
    Position.translate (-v) (Position.translate v p) = p := by
  ext i
  calc
    -v i + (v i + p i) = (-v i + v i) + p i :=
      (add_assoc (-v i) (v i) (p i)).symm
    _ = p i := by simp

@[simp]
theorem Position.translate_neg_left {d : ℕ} (v p : Position d) :
    Position.translate v (Position.translate (-v) p) = p := by
  simpa using Position.translate_neg (-v) p

@[simp]
theorem Position.translate_sub_translate {d : ℕ} (v p q : Position d) :
    Position.translate v p - Position.translate v q = p - q := by
  ext i
  exact add_sub_add_left_eq_sub (p i) (q i) (v i)

/-- Translating by a fixed vector is injective. -/
theorem Position.translate_injective {d : ℕ} (v : Position d) :
    Function.Injective (Position.translate v) := by
  intro p q h
  have h' := congrArg (Position.translate (-v)) h
  simpa using h'

/-- **One coordinate separates two lattice points.**

This is the whole content of a cell disequality: a witness axis, and an
integer inequality along it.  Layouts generate such disequalities in bulk —
every "this cell is not that cell" obligation is one — and the alternative is
to decide equality of the two points as functions `Fin d → ℤ`, which enumerates
all `d` coordinates and needs the coordinates to be literals.

The arithmetic form is not merely faster.  It holds symbolically, so a
disequality between cells whose coordinates are affine in a layout parameter is
proved once, for every value of that parameter.  A decision procedure run on
literal coordinates proves it only for the values that were literal, and has to
be rerun — or silently breaks — when the layout parameter changes. -/
theorem Position.ne_of_coord {d : ℕ} {p q : Position d} (i : Fin d)
    (h : p i ≠ q i) : p ≠ q :=
  fun hpq => h (congrFun hpq i)

/-- The converse: distinct lattice points differ along some axis.  Together
with `Position.ne_of_coord` this says a disequality of points *is* a
disequality of integers, with nothing lost in either direction. -/
theorem Position.exists_coord_ne {d : ℕ} {p q : Position d} (h : p ≠ q) :
    ∃ i, p i ≠ q i := by
  by_contra hc
  exact h (funext fun i => Classical.byContradiction fun hi => hc ⟨i, hi⟩)

end Geometry
end Tile


