-- Prove2me | Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
-- name    : Tile_Geometry_Grid_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T16:59:11.930816+00:00
-- url     : https://prove2.me/theorems/be0afbd8-434a-4958-b01c-01209a26cdfd
-- title:
--   Tile.Geometry.Grid
-- statement:
--   Module `Tile.Geometry.Grid` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Geometry/Grid.lean

import Definitions.hex_5c.hex_92.Def_Tile_Geometry_Direction_r3

/-!
# Grid adjacency

Section 2.2 of the paper uses the full grid graph on `ℤᵈ`. Its edges connect
points separated by one signed coordinate step. We take that step description
as the primitive relation; the paper's L1-norm formulation will be proved as a
characterization in a separate arithmetic layer.

Keeping adjacency existential exposes the direction of an edge without adding
an unordered-edge quotient. Symmetry follows from the opposite direction, and
translation invariance follows from the additive lattice action.
-/

namespace Tile
namespace Geometry

/-- Two lattice positions are grid-adjacent when one is obtained from the other
by a signed unit coordinate step. -/
def Adjacent {d : ℕ} (p q : Position d) : Prop :=
  ∃ e : Direction d, q = Position.translate e.step p

namespace Adjacent

theorem of_step {d : ℕ} (p : Position d) (e : Direction d) :
    Adjacent p (Position.translate e.step p) := ⟨e, rfl⟩

theorem not_self {d : ℕ} (p : Position d) : ¬Adjacent p p := by
  rintro ⟨e, h⟩
  apply Direction.step_ne_zero e
  have hsub := congrArg (fun q : Position d => q - p) h
  simpa [Position.translate] using hsub.symm

theorem ne {d : ℕ} {p q : Position d} (h : Adjacent p q) : p ≠ q := by
  intro hpq
  subst q
  exact not_self p h

/-- Grid adjacency is symmetric because every signed axis has an opposite. -/
theorem symm {d : ℕ} {p q : Position d} (h : Adjacent p q) : Adjacent q p := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e.opposite, ?_⟩
  symm
  rw [Direction.step_opposite]
  exact Position.translate_neg e.step p

/-- Translating both endpoints preserves a grid edge. -/
theorem translate {d : ℕ} (v : Position d) {p q : Position d}
    (h : Adjacent p q) :
    Adjacent (Position.translate v p) (Position.translate v q) := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e, ?_⟩
  ext i
  simp only [Position.translate_apply, Direction.step]
  exact add_left_comm (v i) (e.step i) (p i)

/-- Adjacency is exactly invariant, rather than merely preserved, under a
common translation of both endpoints. -/
theorem translate_iff {d : ℕ} (v p q : Position d) :
    Adjacent (Position.translate v p) (Position.translate v q) ↔ Adjacent p q := by
  constructor
  · intro h
    have h' := translate (-v) h
    simpa using h'
  · exact translate v

/-- An oriented grid edge has a unique signed direction. -/
theorem direction_unique {d : ℕ} {p q : Position d} {e f : Direction d}
    (he : q = Position.translate e.step p)
    (hf : q = Position.translate f.step p) : e = f := by
  apply Direction.step_injective
  ext i
  exact add_right_cancel (congrFun (he.symm.trans hf) i)

/-- The existential witness in `Adjacent` is unique, even though keeping it
existential is the most convenient primitive interface. -/
theorem existsUnique_direction {d : ℕ} {p q : Position d}
    (h : Adjacent p q) :
    ∃! e : Direction d, q = Position.translate e.step p := by
  rcases h with ⟨e, he⟩
  exact ⟨e, he, fun f hf => direction_unique hf he⟩

end Adjacent
end Geometry
end Tile


