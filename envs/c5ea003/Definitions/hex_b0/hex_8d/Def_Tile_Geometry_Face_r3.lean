-- Prove2me | Definitions.hex_b0.hex_8d.Def_Tile_Geometry_Face_r3
-- name    : Tile_Geometry_Face_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T16:59:31.409261+00:00
-- url     : https://prove2.me/theorems/b08d3bff-b5ef-4643-b411-3d325a94f7ac
-- title:
--   Tile.Geometry.Face
-- statement:
--   Module `Tile.Geometry.Face` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Geometry/Face.lean

import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3

/-!
# Oriented grid faces

Window movies in Meunier et al., Definition 3.2 (paper pp. 12--13), record
glues crossing a cut.  A face must retain its orientation: the same physical
cell boundary has one face based at either endpoint, and glue lookup depends
on which tile owns that endpoint.  The `mate` involution relates the two
orientations without quotienting them into an unordered edge.
-/

namespace Tile
namespace Geometry

/-- An oriented face of a grid cell: its owning cell and outward direction. -/
@[ext]
structure Face (d : ℕ) where
  cell : Position d
  direction : Direction d
  deriving DecidableEq

namespace Face

/-- The oriented face of `p` in direction `e`. -/
def based {d : ℕ} (p : Position d) (e : Direction d) : Face d := ⟨p, e⟩

/-- The cell across an oriented face. -/
def neighbor {d : ℕ} (f : Face d) : Position d :=
  Position.translate f.direction.step f.cell

@[simp]
theorem based_cell {d : ℕ} (p : Position d) (e : Direction d) :
    (based p e).cell = p := rfl

@[simp]
theorem based_direction {d : ℕ} (p : Position d) (e : Direction d) :
    (based p e).direction = e := rfl

@[simp]
theorem based_neighbor {d : ℕ} (p : Position d) (e : Direction d) :
    (based p e).neighbor = Position.translate e.step p := rfl

/-- The same physical face, oriented from the neighboring cell. -/
def mate {d : ℕ} (f : Face d) : Face d :=
  ⟨f.neighbor, f.direction.opposite⟩

/-- Translate the owning cell of a face while preserving its direction. -/
def translate {d : ℕ} (v : Position d) (f : Face d) : Face d :=
  ⟨Position.translate v f.cell, f.direction⟩

@[simp]
theorem neighbor_apply {d : ℕ} (f : Face d) (i : Fin d) :
    f.neighbor i = f.direction.step i + f.cell i := rfl

@[simp]
theorem mate_cell {d : ℕ} (f : Face d) : f.mate.cell = f.neighbor := rfl

@[simp]
theorem mate_direction {d : ℕ} (f : Face d) :
    f.mate.direction = f.direction.opposite := rfl

@[simp]
theorem mate_neighbor {d : ℕ} (f : Face d) : f.mate.neighbor = f.cell := by
  simp [neighbor, mate]

/-- Reversing the orientation twice returns the original face. -/
@[simp]
theorem mate_mate {d : ℕ} (f : Face d) : f.mate.mate = f := by
  apply Face.ext
  · simp
  · simp

/-- No oriented face is its own reverse because a grid step is nonzero. -/
theorem mate_ne_self {d : ℕ} (f : Face d) : f.mate ≠ f := by
  intro h
  have hcell := congrArg Face.cell h
  exact Adjacent.not_self f.cell ⟨f.direction, by simpa [neighbor] using hcell.symm⟩

@[simp]
theorem translate_cell {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).cell = Position.translate v f.cell := rfl

@[simp]
theorem translate_direction {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).direction = f.direction := rfl

/-- Translating a face translates the cell on its far side by the same vector. -/
theorem translate_neighbor {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).neighbor = Position.translate v f.neighbor := by
  ext i
  simp only [neighbor_apply, translate_direction, translate_cell,
    Position.translate_apply]
  ac_rfl

/-- Translation commutes with reversing face orientation. -/
@[simp]
theorem translate_mate {d : ℕ} (v : Position d) (f : Face d) :
    f.mate.translate v = (f.translate v).mate := by
  apply Face.ext
  · exact (translate_neighbor v f).symm
  · rfl

@[simp]
theorem translate_zero {d : ℕ} (f : Face d) : f.translate 0 = f := by
  apply Face.ext
  · simp [translate, Position.translate]
  · rfl

theorem translate_translate {d : ℕ} (u v : Position d) (f : Face d) :
    (f.translate v).translate u = f.translate (u + v) := by
  apply Face.ext
  · exact Position.translate_translate u v f.cell
  · rfl

/-- Translation of oriented faces is injective. -/
theorem translate_injective {d : ℕ} (v : Position d) :
    Function.Injective (translate v) := by
  intro first second heq
  apply Face.ext
  · exact Position.translate_injective v
      (congrArg Face.cell heq)
  · simpa [translate] using congrArg Face.direction heq

@[simp]
theorem translate_neg {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).translate (-v) = f := by
  apply Face.ext
  · simp [translate, Position.translate]
  · rfl

@[simp]
theorem translate_neg_left {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate (-v)).translate v = f := by
  simpa using translate_neg (-v) f

/-- A grid adjacency determines exactly one oriented face based at its first
endpoint. -/
theorem existsUnique_between {d : ℕ} {p q : Position d} (h : Adjacent p q) :
    ∃! f : Face d, f.cell = p ∧ f.neighbor = q := by
  rcases h with ⟨e, he⟩
  refine ⟨⟨p, e⟩, ⟨rfl, he.symm⟩, ?_⟩
  intro f hf
  have hcell : f.cell = p := hf.1
  have hdirection : q = Position.translate f.direction.step p := by
    calc
      q = f.neighbor := hf.2.symm
      _ = Position.translate f.direction.step f.cell := rfl
      _ = Position.translate f.direction.step p := congrArg _ hcell
  apply Face.ext hcell
  exact Adjacent.direction_unique (e := f.direction) (f := e) hdirection he

end Face
end Geometry
end Tile


