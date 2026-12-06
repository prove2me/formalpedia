-- Prove2me | Theorems.hex_07.hex_19.Thm_MW17_emptyUndefined_of_seedShape
-- name    : MW17.emptyUndefined_of_seedShape
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:31.016569+00:00
-- url     : https://prove2.me/theorems/071952ac-c7bd-4e18-9a7c-0e5d62cdd551
-- title:
--   Shape form of Theorem 6.1: a represented singleton seed forces empty content to be undecoded
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, `S` is a planar aTAM system, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation. If the represented seed $R^*(\sigma)$ has the same support as the seed of $\mathcal T_N$, namely the single origin cell, then $R$ does not decode the empty block content: `R.EmptyUndefined`. Reason: a decoded empty block would put a tile at every cell far from the seed in the represented seed, contradicting that its support is a singleton. This lemma lets the clean/fuzz-permitting form of the theorem treat empty blocks as unoccupied.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (Section 6) and Definition 2.1; shape-form refactoring, tile 142ce52f3, Tile/MW17/Thm_MW17_shape.lean and Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- A represented singleton finite seed forces the empty local content to be
undefined. This is used for T in the clean/fuzz-permitting form. -/
theorem emptyUndefined_of_seedShape
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hseed : SeedShapeMatches S N m R) :
    R.EmptyUndefined := by sorry

end MW17
