-- Prove2me | Definitions.hex_01.hex_2d.Def_Tile_Geometry_Reachability_r3
-- name    : Tile_Geometry_Reachability_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:01:54.670451+00:00
-- url     : https://prove2.me/theorems/012d4829-4333-4e4b-b070-c87ba449a076
-- title:
--   Tile.Geometry.Reachability
-- statement:
--   Module `Tile.Geometry.Reachability` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Geometry/Reachability.lean

import Definitions.hex_4a.hex_85.Def_Tile_Geometry_Window_r3
import Mathlib.Logic.Relation

/-!
# Reachability and Boolean path crossing

Connectivity arguments are parameterized by an arbitrary edge relation. This
keeps grid adjacency, positive bonds, and future model-specific contact graphs
distinct while sharing the same path induction. The main crossing theorem is
the logical content behind the visual statement that a two-coloured path with
opposite endpoint colours must cross the drawn boundary.
-/

namespace Tile
namespace Geometry

/-- Restrict an edge relation to endpoints lying in a specified set. -/
def RestrictedEdge {α : Type*} (R : α → α → Prop) (S : Set α) :
    α → α → Prop := fun x y => x ∈ S ∧ y ∈ S ∧ R x y

/-- Every two members of a set are connected by the restricted relation. -/
def ConnectedWithin {α : Type*} (R : α → α → Prop) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
    Relation.ReflTransGen (RestrictedEdge R S) x y

/-- A relation path whose endpoints receive different Boolean values contains
an actual side-changing edge. No planarity or picture is used. -/
theorem exists_crossing_of_reflTransGen {α : Type*} {R : α → α → Prop}
    {w : α → Bool} {a b : α} (hpath : Relation.ReflTransGen R a b)
    (hside : w a ≠ w b) :
    ∃ x y, R x y ∧ w x ≠ w y := by
  revert hside
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro h
      exact (h rfl).elim
  | @head a c hac _ ih =>
      intro hab
      by_cases hacross : w a ≠ w c
      · exact ⟨a, c, hac, hacross⟩
      · have heq : w a = w c := of_not_not hacross
        exact ih (fun hcb => hab (heq.trans hcb))

/-- Reflexive-transitive reachability reverses when the underlying edge
relation is symmetric. -/
theorem reflTransGen_symm_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) {x y : α}
    (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      exact (Relation.ReflTransGen.single (hsymm hyz)).trans ih

/-- If every edge of a new relation is either old or exceptional, then every
new-relation path is wholly old or contains an exceptional edge.  This is the
graph-theoretic kernel behind locating the first newly completed visual path. -/
theorem reflTransGen_old_or_exceptional {α : Type*}
    {old new exceptional : α → α → Prop}
    (hedge : ∀ ⦃x y⦄, new x y → old x y ∨ exceptional x y)
    {x y : α} (hpath : Relation.ReflTransGen new x y) :
    Relation.ReflTransGen old x y ∨ ∃ first second, exceptional first second := by
  induction hpath with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail hprefix hlast ih =>
      rcases ih with hold | ⟨u, v, hexceptional⟩
      · rcases hedge hlast with holdLast | hexceptional
        · exact Or.inl (hold.tail holdLast)
        · exact Or.inr ⟨_, _, hexceptional⟩
      · exact Or.inr ⟨u, v, hexceptional⟩

/-- Grid-connected occupied endpoints on opposite shores force an oriented
window-boundary face somewhere along the occupied path. -/
theorem connectedWithin_crosses_window {d : ℕ} (w : Window d)
    (S : Set (Position d)) (hconnected : ConnectedWithin Adjacent S)
    {p q : Position d} (hp : p ∈ S) (hq : q ∈ S) (hside : w p ≠ w q) :
    ∃ f : Face d,
      f.cell ∈ S ∧ f.neighbor ∈ S ∧ f ∈ w.boundary := by
  have hpath := hconnected hp hq
  rcases exists_crossing_of_reflTransGen hpath hside with
    ⟨x, y, hxy, hcross⟩
  rcases hxy with ⟨hx, hy, hadj⟩
  rcases (Window.adjacent_crosses_iff w hadj).mp hcross with
    ⟨f, hf, _⟩
  exact ⟨f, by simpa [hf.1] using hx, by simpa [hf.2.1] using hy, hf.2.2⟩

end Geometry
end Tile


