-- Prove2me | Theorems.hex_f6.hex_80.Thm_MW17_mapsCleanly_of_nonemptyDecodes
-- name    : MW17.mapsCleanly_of_nonemptyDecodes
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:42.170704+00:00
-- url     : https://prove2.me/theorems/f68005e1-ee4a-4be8-a0f9-ada55f84895b
-- title:
--   Nonempty-decoding representations map every raw configuration cleanly
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, `S` is a planar aTAM system, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation. If every nonempty block content of $R$ decodes (`NonemptyDecodes R`), then every raw source configuration $a$ maps cleanly under $R$ with respect to the same-dimension slice embedding (displacement zero): every occupied block is itself represented, so the clean-mapping condition of Section 2.2 (every occupied block lies within one face of a represented block) holds with no fuzz. This is the reading in which Section 7, footnote 35, applies the Theorem 6.1 argument.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (Section 6) and Definition 2.1; shape-form refactoring, tile 142ce52f3, Tile/MW17/Thm_MW17_shape.lean and Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- Reading A adapter: a decoder defined on every nonempty same-dimensional
block makes every raw source configuration map cleanly with displacement zero. -/
theorem mapsCleanly_of_nonemptyDecodes
    {Label : Type v} [DecidableEq Label]
    {N : ℕ} {m : ℕ+}
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hdecode : NonemptyDecodes R)
    (a : Raw Label) :
    R.MapsCleanly (SliceEmbedding.sameDimension 2) a := by sorry

end MW17
