-- Prove2me | Theorems.hex_2c.hex_b2.Thm_MW17_shapeFacts_of_clean_terminal_shapes
-- name    : MW17.shapeFacts_of_clean_terminal_shapes
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:23.443+00:00
-- url     : https://prove2.me/theorems/2cb29c76-2846-4a56-a7af-d6068e0bfc69
-- title:
--   Terminal shapes, a clean seed and clean terminal assemblies give the three facts used by Theorem 6.1
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, `S` is a planar aTAM system, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation. Assume `EquivalentTerminalShapes S N m R` (equality of terminal supports with $\mathcal T_N$), `SeedShapeMatches S N m R`, that the seed maps cleanly under $R$, and that every producible terminal assembly maps cleanly. Then `ShapeFacts S N m` holds: (Z) every producible tile lies in the simulation zone (extend a producible assembly to a terminal one, whose represented support is the flipped L, so every block that is occupied lies in the zone, the adjacent-block fuzz permitted by the clean-mapping condition of Section 2.2 included); (Seed) every seed tile lies in $[-m,2m)^2$ (the represented seed is the origin cell, and the origin block together with its four face neighbours is contained in that cage); (T) every producible terminal assembly occupies block $(N+1,10)$. The hypothesis that $\mathcal S$ has temperature one is part of the statement (it is used to extend producible assemblies to terminal ones).
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (Section 6) and Definition 2.1; shape-form refactoring, tile 142ce52f3, Tile/MW17/Thm_MW17_shape.lean and Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- Reading B adapter: terminal-support equality, represented-seed equality,
seed cleanliness, and terminal cleanliness derive exactly Z, Seed, and T.
Adjacent fuzz remains permitted. -/
theorem shapeFacts_of_clean_terminal_shapes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ShapeFacts S N m := by sorry

end MW17
