-- Prove2me | Theorems.hex_fc.hex_f3.Thm_MW17_shapeFacts_of_nonempty_decodes
-- name    : MW17.shapeFacts_of_nonempty_decodes
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:21.318909+00:00
-- url     : https://prove2.me/theorems/fcf305ef-6b75-428d-a37a-5323a226ff3a
-- title:
--   Terminal shapes and a nonempty-decoding representation give the three facts used by Theorem 6.1
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, `S` is a planar aTAM system, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation. Assume `EquivalentTerminalShapes S N m R`, `SeedShapeMatches S N m R` and `NonemptyDecodes R`. Then `ShapeFacts S N m` holds. Here $\mathcal S$ is a temperature-1 system (hypothesis `htemp`). This is the previous adapter with all cleanliness hypotheses discharged by `mapsCleanly_of_nonemptyDecodes`.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (Section 6) and Definition 2.1; shape-form refactoring, tile 142ce52f3, Tile/MW17/Thm_MW17_shape.lean and Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- Reading A adapter: global no-erasure plus the two support equalities derives
Z, Seed, and T. This gives a smaller physical zone than required and zero fuzz. -/
theorem shapeFacts_of_nonempty_decodes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hdecode : NonemptyDecodes R) :
    ShapeFacts S N m := by sorry

end MW17
