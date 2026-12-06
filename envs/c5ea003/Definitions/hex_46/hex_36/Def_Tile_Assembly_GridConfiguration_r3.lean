-- Prove2me | Definitions.hex_46.hex_36.Def_Tile_Assembly_GridConfiguration_r3
-- name    : Tile_Assembly_GridConfiguration_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:00:22.745562+00:00
-- url     : https://prove2.me/theorems/463604f8-aeb4-4102-8891-e8bb832c3d25
-- title:
--   Tile.Assembly.GridConfiguration
-- statement:
--   Module `Tile.Assembly.GridConfiguration` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Assembly/GridConfiguration.lean

import Definitions.hex_9e.hex_66.Def_Tile_Assembly_Configuration
import Definitions.hex_4a.hex_85.Def_Tile_Geometry_Window_r3

/-!
# Integer-grid configuration operations

This module specializes generic partial configurations to the translation
action and Boolean shores of the integer lattice.  It contains no glue or
growth semantics, so the same decomposition laws apply to any payload placed
on this grid.
-/

namespace Tile
namespace Configuration

/-- Translate a grid configuration by precomposition with subtraction. -/
def translate {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    Configuration (Geometry.Position d) α :=
  fun p => c (p - v)

/-- Retain exactly the cells on one Boolean shore. -/
def onSide {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d)
    (side : Bool) : Configuration (Geometry.Position d) α :=
  fun p => if w p = side then c p else none

@[simp]
theorem translate_apply {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) (p : Geometry.Position d) :
    c.translate v (Geometry.Position.translate v p) = c p := by
  simp [translate, Geometry.Position.translate]

theorem onSide_isSubconfiguration {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d)
    (side : Bool) : IsSubconfiguration (c.onSide w side) c := by
  intro p x hx
  unfold onSide at hx
  split at hx
  · exact hx
  · simp at hx

/-- Opposite shores cannot make competing occupied claims. -/
theorem onSide_compatible {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d) :
    Compatible (c.onSide w false) (c.onSide w true) := by
  intro p x y hx hy
  cases hside : w p <;> simp [onSide, hside] at hx hy

/-- Restricting to both shores and joining reconstructs the original
configuration exactly. -/
theorem join_onSides {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d) :
    join (c.onSide w false) (c.onSide w true) (onSide_compatible c w) = c := by
  funext p
  cases hside : w p <;> cases hvalue : c p <;>
    simp [join, onSide, hside, hvalue]

/-- Translation commutes with restricting a configuration to a translated
shore. -/
theorem translate_onSide {d : ℕ} {α : Type*}
    (v : Geometry.Position d) (c : Configuration (Geometry.Position d) α)
    (w : Geometry.Window d) (side : Bool) :
    (c.onSide w side).translate v =
      (c.translate v).onSide (w.translate v) side := by
  funext p
  simp only [translate, onSide, Geometry.Window.translate]

/-- Translating a one-cell placement translates exactly its target cell. -/
theorem translate_place {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α)
    (p : Geometry.Position d) (value : α) :
    (c.place p value).translate v =
      (c.translate v).place (Geometry.Position.translate v p) value := by
  funext q
  by_cases hq : q = Geometry.Position.translate v p
  · subst q
    rw [translate_apply]
    simp
  · have hpreimage : q - v ≠ p := by
      intro h
      apply hq
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply] at hi
      simp only [Geometry.Position.translate_apply]
      omega
    simp [translate, place, hq, hpreimage]

end Configuration
end Tile


