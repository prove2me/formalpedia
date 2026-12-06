-- Prove2me | Definitions.hex_ec.hex_b7.Def_Tile_Blocks_Embedding
-- name    : Tile_Blocks_Embedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-13T03:16:05.695396+00:00
-- url     : https://prove2.me/theorems/ecb7188d-20c5-4171-9ab0-06fe43af1717
-- title:
--   Typed target slices inside simulator grids
-- statement:
--   # Typed target slices inside simulator grids
--
--   The cross-dimensional notation on page 11 of Meunier et al. uses one symbol
--   both for a target-to-simulator embedding and for a simulator-to-target
--   projection.  Those maps have opposite types.  This module records the minimal
--   typed repair: an additive embedding, an additive retraction, and a proof that
--   projection after embedding is the identity.
--
--   The abstraction is independent of blocks and tile semantics.  Equal-dimensional
--   simulation uses the identity instance.  The paper's 2D-in-3D construction uses
--   the canonical macroblock plane `z = 0`.
--
--   **Formalization Note** Verbatim module `Tile.Blocks.Embedding` of the tile formalization (repository commit `e107be34`, branch codex-c7-integration), ported to the platform environment; project imports point at the sibling definition bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/e107be345cc7fb3ed5d6e9d5399b0d9553ec907a/Tile/Blocks/Embedding.lean

import Definitions.hex_c6.hex_c5.Def_Tile_Geometry_Position
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.FinCases

/-!
# Typed target slices inside simulator grids

The cross-dimensional notation on page 11 of Meunier et al. uses one symbol
both for a target-to-simulator embedding and for a simulator-to-target
projection.  Those maps have opposite types.  This module records the minimal
typed repair: an additive embedding, an additive retraction, and a proof that
projection after embedding is the identity.

The abstraction is independent of blocks and tile semantics.  Equal-dimensional
simulation uses the identity instance.  The paper's 2D-in-3D construction uses
the canonical macroblock plane `z = 0`.
-/

namespace Tile
namespace Blocks

/-- A distinguished copy of a target lattice inside a simulator lattice.

`targetDim` comes first: `embed` sends target macroblock coordinates to the
simulator grid, while `project` forgets auxiliary simulator coordinates.  Both
maps are additive so scale-aligned translation laws do not require extra
geometric assumptions. -/
@[ext]
structure SliceEmbedding (targetDim simulatorDim : ℕ) where
  embed : Geometry.Position targetDim →+ Geometry.Position simulatorDim
  project : Geometry.Position simulatorDim →+ Geometry.Position targetDim
  project_embed : Function.LeftInverse project embed

namespace SliceEmbedding

variable {targetDim simulatorDim : ℕ}

/-- A simulator macroblock lies on the distinguished target slice exactly
when embedding its projection recovers it. -/
def OnSlice (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position simulatorDim) : Prop :=
  e.embed (e.project p) = p

@[simp]
theorem project_embed_apply (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position targetDim) :
    e.project (e.embed p) = p :=
  e.project_embed p

theorem embed_injective (e : SliceEmbedding targetDim simulatorDim) :
    Function.Injective e.embed :=
  e.project_embed.injective

@[simp]
theorem onSlice_embed (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position targetDim) :
    e.OnSlice (e.embed p) := by
  simp [OnSlice]

/-- The semantic slice is exactly the range of the typed embedding. -/
theorem onSlice_iff_mem_range (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position simulatorDim) :
    e.OnSlice p ↔ p ∈ Set.range e.embed := by
  constructor
  · intro hp
    exact ⟨e.project p, hp⟩
  · rintro ⟨q, rfl⟩
    exact e.onSlice_embed q

/-- Projection is injective after restricting its domain to the target
slice. -/
theorem project_injective_onSlice (e : SliceEmbedding targetDim simulatorDim)
    {p q : Geometry.Position simulatorDim}
    (hp : e.OnSlice p) (hq : e.OnSlice q)
    (hproject : e.project p = e.project q) : p = q := by
  rw [← hp, ← hq, hproject]

/-- Target coordinates are equivalent to simulator coordinates on the
distinguished slice. -/
def sliceEquiv (e : SliceEmbedding targetDim simulatorDim) :
    Geometry.Position targetDim ≃
      {p : Geometry.Position simulatorDim // e.OnSlice p} where
  toFun p := ⟨e.embed p, e.onSlice_embed p⟩
  invFun p := e.project p.1
  left_inv p := e.project_embed p
  right_inv p := by
    apply Subtype.ext
    exact p.2

/-- Embedding commutes with lattice translation because it is additive. -/
@[simp]
theorem embed_translate (e : SliceEmbedding targetDim simulatorDim)
    (v p : Geometry.Position targetDim) :
    e.embed (Geometry.Position.translate v p) =
      Geometry.Position.translate (e.embed v) (e.embed p) := by
  exact e.embed.map_add v p

/-- Projection commutes with lattice translation because it is additive. -/
@[simp]
theorem project_translate (e : SliceEmbedding targetDim simulatorDim)
    (v p : Geometry.Position simulatorDim) :
    e.project (Geometry.Position.translate v p) =
      Geometry.Position.translate (e.project v) (e.project p) := by
  exact e.project.map_add v p

/-- Translating a slice point by an embedded target vector stays on the
slice. -/
theorem onSlice_translate (e : SliceEmbedding targetDim simulatorDim)
    (v : Geometry.Position targetDim) {p : Geometry.Position simulatorDim}
    (hp : e.OnSlice p) :
    e.OnSlice (Geometry.Position.translate (e.embed v) p) := by
  simp only [OnSlice, project_translate, project_embed_apply, embed_translate]
  rw [hp]

/-- Equal-dimensional simulation uses no coordinate repair. -/
def sameDimension (d : ℕ) : SliceEmbedding d d where
  embed := AddMonoidHom.id _
  project := AddMonoidHom.id _
  project_embed _ := rfl

@[simp]
theorem sameDimension_embed (d : ℕ) (p : Geometry.Position d) :
    (sameDimension d).embed p = p := rfl

@[simp]
theorem sameDimension_project (d : ℕ) (p : Geometry.Position d) :
    (sameDimension d).project p = p := rfl

@[simp]
theorem sameDimension_onSlice (d : ℕ) (p : Geometry.Position d) :
    (sameDimension d).OnSlice p := rfl

/-- Canonical embedding of a two-dimensional target macrogrid into the
`z = 0` plane of a three-dimensional simulator macrogrid. -/
def plane2In3 : SliceEmbedding 2 3 where
  embed :=
    { toFun := fun p => ![p 0, p 1, 0]
      map_zero' := by
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl }
  project :=
    { toFun := fun p => ![p 0, p 1]
      map_zero' := by
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl }
  project_embed p := by
    ext i
    fin_cases i <;> rfl

@[simp]
theorem plane2In3_embed (p : Geometry.Position 2) :
    plane2In3.embed p = ![p 0, p 1, 0] := rfl

@[simp]
theorem plane2In3_project (p : Geometry.Position 3) :
    plane2In3.project p = ![p 0, p 1] := rfl

/-- For the repaired 2D-in-3D interpretation, being on the canonical
macroblock slice is exactly having macroblock height zero. -/
theorem plane2In3_onSlice_iff (p : Geometry.Position 3) :
    plane2In3.OnSlice p ↔ p 2 = 0 := by
  constructor
  · intro hp
    have hcoord := congrFun hp 2
    simpa [OnSlice, plane2In3] using hcoord.symm
  · intro hz
    unfold OnSlice
    ext i
    fin_cases i <;> simp [plane2In3, hz]

end SliceEmbedding
end Blocks
end Tile


