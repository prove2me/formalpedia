-- Prove2me | Definitions.hex_4a.hex_85.Def_Tile_Geometry_Window_r3
-- name    : Tile_Geometry_Window_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:00:01.212569+00:00
-- url     : https://prove2.me/theorems/4a85719f-f70d-46e3-8773-51a6efcc90c9
-- title:
--   Tile.Geometry.Window
-- statement:
--   Module `Tile.Geometry.Window` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Geometry/Window.lean

import Definitions.hex_b0.hex_8d.Def_Tile_Geometry_Face_r3
import Mathlib.Data.Set.Basic

/-!
# Windows as total side predicates

Definition 3.1 of Meunier et al. (paper p. 12) presents a window as a cut-set.
For formal geometric reasoning we use the equivalent normal form planned in
`UNDERSTANDING.md`: a total Boolean side predicate.  Its boundary is derived
as every oriented unit face whose endpoints receive different side values.
Thus the drawn cut contributes no additional trusted information.

Translation uses precomposition by subtraction.  This convention makes a
translated predicate classify a translated point exactly as the original
predicate classified its preimage.
-/

namespace Tile
namespace Geometry

/-- A total partition of lattice cells into two shores. -/
abbrev Window (d : ℕ) := Position d → Bool

namespace Window

/-- Translate a side predicate by precomposing with inverse translation. -/
def translate {d : ℕ} (v : Position d) (w : Window d) : Window d :=
  fun p => w (p - v)

/-- The exact oriented boundary derived from a total side predicate. -/
def boundary {d : ℕ} (w : Window d) : Set (Face d) :=
  {f | w f.cell ≠ w f.neighbor}

/-- Cells assigned a specified side value. -/
def shore {d : ℕ} (w : Window d) (side : Bool) : Set (Position d) :=
  {p | w p = side}

@[simp]
theorem translate_apply {d : ℕ} (v : Position d) (w : Window d)
    (p : Position d) : w.translate v (Position.translate v p) = w p := by
  simp [translate, Position.translate]

@[simp]
theorem mem_boundary {d : ℕ} (w : Window d) (f : Face d) :
    f ∈ w.boundary ↔ w f.cell ≠ w f.neighbor := Iff.rfl

/-- A physical crossing belongs to the boundary in both orientations. -/
@[simp]
theorem mate_mem_boundary_iff {d : ℕ} (w : Window d) (f : Face d) :
    f.mate ∈ w.boundary ↔ f ∈ w.boundary := by
  simp only [mem_boundary, Face.mate_cell, Face.mate_neighbor]
  exact ne_comm

/-- Pointwise covariance of the derived boundary under translation. -/
@[simp]
theorem translate_face_mem_boundary_iff {d : ℕ} (v : Position d)
    (w : Window d) (f : Face d) :
    f.translate v ∈ (w.translate v).boundary ↔ f ∈ w.boundary := by
  simp only [mem_boundary, Face.translate_cell, Face.translate_neighbor,
    translate_apply]

/-- Exact set-level covariance: translating a window translates every and
only its boundary faces. -/
theorem boundary_translate {d : ℕ} (v : Position d) (w : Window d) :
    (w.translate v).boundary = Face.translate v '' w.boundary := by
  ext f
  constructor
  · intro hf
    refine ⟨f.translate (-v), ?_, ?_⟩
    · apply (translate_face_mem_boundary_iff v w (f.translate (-v))).mp
      simpa only [Face.translate_neg_left] using hf
    · exact Face.translate_neg_left v f
  · rintro ⟨f, hf, rfl⟩
    exact (translate_face_mem_boundary_iff v w f).mpr hf

@[simp]
theorem translate_neg {d : ℕ} (v : Position d) (w : Window d) :
    (w.translate v).translate (-v) = w := by
  funext p
  simp [translate]

@[simp]
theorem translate_neg_left {d : ℕ} (v : Position d) (w : Window d) :
    (w.translate (-v)).translate v = w := by
  simpa using translate_neg (-v) w

/-- The two shores are complementary at every cell. -/
theorem shore_complement {d : ℕ} (w : Window d) (p : Position d) :
    p ∈ w.shore false ↔ p ∉ w.shore true := by
  cases h : w p <;> simp [shore, h]

/-- Boundary membership is exactly side disagreement; there are no omitted
or diagram-only boundary edges. -/
theorem adjacent_crosses_iff {d : ℕ} (w : Window d) {p q : Position d}
    (h : Adjacent p q) :
    w p ≠ w q ↔ ∃! f : Face d,
      f.cell = p ∧ f.neighbor = q ∧ f ∈ w.boundary := by
  rcases Face.existsUnique_between h with ⟨f, hf, hunique⟩
  constructor
  · intro hcross
    refine ⟨f, ⟨hf.1, hf.2, ?_⟩, ?_⟩
    · simpa [hf.1, hf.2] using hcross
    · intro g hg
      exact hunique g ⟨hg.1, hg.2.1⟩
  · rintro ⟨f, hf, _⟩
    simpa [hf.1, hf.2.1] using hf.2.2

end Window
end Geometry
end Tile


