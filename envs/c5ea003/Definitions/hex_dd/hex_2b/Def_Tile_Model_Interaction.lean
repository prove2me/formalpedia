-- Prove2me | Definitions.hex_dd.hex_2b.Def_Tile_Model_Interaction
-- name    : Tile_Model_Interaction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-13T01:58:41.31326+00:00
-- url     : https://prove2.me/theorems/dd2ba210-04c0-418b-b4ae-3dc846fc52c6
-- title:
--   Symmetric local interaction laws
-- statement:
--   # Symmetric local interaction laws
--
--   This carrier isolates the common shape of face-to-face interactions from any
--   particular glue convention.  The standard aTAM glue rule is one instance;
--   models with different local port states may provide another law while reusing
--   the finite-neighborhood arithmetic.
--
--   **Formalization Note** Verbatim module `Tile.Model.Interaction` of the tile formalization (repository commit `e107be34`, branch codex-c7-integration), ported to the platform environment; project imports point at the sibling definition bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/e107be345cc7fb3ed5d6e9d5399b0d9553ec907a/Tile/Model/Interaction.lean

import Mathlib.Data.Nat.Basic

/-!
# Symmetric local interaction laws

This carrier isolates the common shape of face-to-face interactions from any
particular glue convention.  The standard aTAM glue rule is one instance;
models with different local port states may provide another law while reusing
the finite-neighborhood arithmetic.
-/

namespace Tile
namespace Model

universe u

/-- A nonnegative, symmetric strength assigned to two abutting port states. -/
structure InteractionLaw (PortState : Type u) where
  strength : PortState → PortState → ℕ
  symmetric : ∀ a b, strength a b = strength b a

end Model
end Tile


