-- Prove2me | Theorems.hex_ec.hex_c2.Thm_MW17_not_equivalentTerminalShapes_of_nonemptyDecodes_wide
-- name    : MW17.not_equivalentTerminalShapes_of_nonemptyDecodes_wide
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:31.125868+00:00
-- url     : https://prove2.me/theorems/ecc23351-4b7e-4d37-abd7-6aba0a22d5a9
-- title:
--   Shape form at $N\ge 20(|S|+1)$ for nonempty-decoding representations
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, `S` is a planar aTAM system, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation. Let $\mathcal S$ be a temperature-1 system, $N\ge 20(|S|+1)$, and $R$ a representation with `NonemptyDecodes R` (every nonempty block decodes, as for the occupancy decoder of Section 7, footnote 35) whose represented seed has the support of the seed of $\mathcal T_N$. Then $\mathcal S$ does not have equivalent terminal shapes with $\mathcal T_N$ under $R$. This is the direct application interface for the Section 7 construction; it is not imposed on general representations.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (Section 6) and Definition 2.1; shape-form refactoring, tile 142ce52f3, Tile/MW17/Thm_MW17_shape.lean and Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- No-erasure corollary of the shape form at the threshold `20 (|U| + 1)`.

Source: Section 7 footnote 35's chosen occupancy decoder.  This is the interface the Section 7
reduction uses; it is not imposed on general representations. -/
theorem not_equivalentTerminalShapes_of_nonemptyDecodes_wide
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hdecode : NonemptyDecodes R)
    (hseed : SeedShapeMatches S N m R) :
    ¬ EquivalentTerminalShapes S N m R := by sorry

end MW17
