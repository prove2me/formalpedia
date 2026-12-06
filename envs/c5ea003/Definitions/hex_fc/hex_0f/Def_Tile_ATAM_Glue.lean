-- Prove2me | Definitions.hex_fc.hex_0f.Def_Tile_ATAM_Glue
-- name    : Tile_ATAM_Glue
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-13T01:59:48.462982+00:00
-- url     : https://prove2.me/theorems/fc0fd1e0-a69c-48ea-87d4-d527b778d3d9
-- title:
--   Standard aTAM glue physics
-- statement:
--   # Standard aTAM glue physics
--
--   Meunier et al., Sections 2.1--2.2 (paper pp. 8--10), assign a fixed
--   nonnegative strength to each glue identity. Abutting faces interact exactly
--   when their identities agree; mismatch contributes zero and does not veto an
--   attachment enabled on another face. `none` represents the unique blank port.
--
--   **Formalization Note** Verbatim module `Tile.ATAM.Glue` of the tile formalization (repository commit `e107be34`, branch codex-c7-integration), ported to the platform environment; project imports point at the sibling definition bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/e107be345cc7fb3ed5d6e9d5399b0d9553ec907a/Tile/ATAM/Glue.lean

import Definitions.hex_dd.hex_2b.Def_Tile_Model_Interaction

/-!
# Standard aTAM glue physics

Meunier et al., Sections 2.1--2.2 (paper pp. 8--10), assign a fixed
nonnegative strength to each glue identity. Abutting faces interact exactly
when their identities agree; mismatch contributes zero and does not veto an
attachment enabled on another face. `none` represents the unique blank port.
-/

namespace Tile
namespace ATAM

/-- A glue identity has a fixed strength throughout one tile system. -/
structure GluePhysics (Label : Type*) where
  strength : Label → ℕ

/-- A standard aTAM face is either blank or carries one glue identity. -/
abbrev GluePort (Label : Type*) := Option Label

namespace GluePhysics

/-- Strength contributed by two standard aTAM ports. -/
def bond {Label : Type*} [DecidableEq Label] (G : GluePhysics Label) :
    GluePort Label → GluePort Label → ℕ
  | some a, some b => if a = b then G.strength a else 0
  | _, _ => 0

@[simp]
theorem bond_none_left {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (b : GluePort Label) : G.bond none b = 0 := by
  cases b <;> rfl

@[simp]
theorem bond_none_right {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a : GluePort Label) : G.bond a none = 0 := by
  cases a <;> rfl

@[simp]
theorem bond_same {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a : Label) :
    G.bond (some a) (some a) = G.strength a := by
  simp [bond]

theorem bond_mismatch {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) {a b : Label} (h : a ≠ b) :
    G.bond (some a) (some b) = 0 := by
  simp [bond, h]

/-- Positive standard-glue interaction exposes one common nonblank identity
of positive system strength. -/
theorem bond_pos_iff {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a b : GluePort Label) :
    0 < G.bond a b ↔
      ∃ label, a = some label ∧ b = some label ∧ 0 < G.strength label := by
  cases a with
  | none => simp
  | some left =>
      cases b with
      | none => simp
      | some right =>
          by_cases h : left = right
          · subst right
            simp [bond]
          · simp [bond, h, Ne.symm h]

/-- Standard glue interaction is symmetric. -/
theorem bond_symmetric {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a b : GluePort Label) :
    G.bond a b = G.bond b a := by
  cases a with
  | none => simp
  | some a =>
      cases b with
      | none => simp
      | some b =>
          by_cases h : a = b
          · subst b
            simp
          · simp [bond, h, Ne.symm h]

/-- The generic symmetric interaction law induced by standard aTAM glues. -/
def interactionLaw {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) : Model.InteractionLaw (GluePort Label) where
  strength := G.bond
  symmetric := G.bond_symmetric

end GluePhysics
end ATAM
end Tile


