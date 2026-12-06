-- Prove2me | Theorems.hex_39.hex_fd.Thm_MW17_Final_shapeFacts_false_of_wide_threshold
-- name    : MW17.Final.shapeFacts_false_of_wide_threshold
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:41.124303+00:00
-- url     : https://prove2.me/theorems/39fd19dd-9e91-47bf-ac5c-6c68e51c0359
-- title:
--   Core of the Theorem 6.1 argument: the three shape facts are contradictory for $N\ge 20(|S|+1)$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, `S` is a planar aTAM system, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation. Let $\mathcal S$ be a temperature-1 system with finite tile set and $N\ge 20(|S|+1)$. Then the conjunction `ShapeFacts S N m` of (Z) producible tiles lie in the simulation zone, (Seed) the seed lies in the cage $[-m,2m)^2$, and (T) every producible terminal assembly occupies block $(N+1,10)$, is impossible: the conclusion is `False`. This is the refactored internal core of the Theorem 6.1 argument (the proof consumes only these three consequences); it is a new proof target, not a corollary of the published `MW17.thm_6_1`, whose hypothesis (equivalent productions) is strictly stronger than terminal-shape equivalence.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (Section 6) and Definition 2.1; shape-form refactoring, tile 142ce52f3, Tile/MW17/Thm_MW17_shape.lean and Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Blocks MW17

universe u v

namespace Final

/-- Core of the Theorem 6.1 argument on `ShapeFacts` only (no representation, no `EquivalentProductions`), at
the threshold `20 (|U| + 1)`: the zone, seed-cage and terminal-hit facts are contradictory.  A proof target obtained by
refactoring the internal proof of Theorem 6.1 to consume `ShapeFacts`; it is not a corollary of the production form
`MW17.thm_6_1`, whose hypothesis `EquivalentProductions` is strictly stronger. -/
theorem shapeFacts_false_of_wide_threshold {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) : False := by sorry

end Final

end MW17
