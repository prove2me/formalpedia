-- Prove2me | Theorems.hex_8b.hex_70.Thm_MW17_Final_shapeFacts_false_of_short_clearance
-- name    : MW17.Final.shapeFacts_false_of_short_clearance
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:22.168503+00:00
-- url     : https://prove2.me/theorems/8b7024f9-2969-4758-afbe-c3264f4ad516
-- title:
--   Core of Theorem 6.1 under the short clearance $|U|(6m+1)+2m+3<Nm$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Let $\mathcal S$ be a temperature-1 system and suppose
--
--   $$|U|\,(6m+1)+2m+3<N\,m .$$
--
--   Then `ShapeFacts S N m` is impossible: (Z) all producible tiles in the simulation zone, (Seed) the seed in $[-m,2m)^2$ and (T) every producible terminal assembly occupying block $(N+1,10)$ cannot hold together.
--
--   This is the whole Theorem 6.1 argument on the three shape facts: the seed lies below the height $h=10m$, the h-successful paths are finitely many, every h-successful path has a record (a visible glue on $\ell$, a Lemma 5.8 pair inside a window of $3|U|m+1$ columns, and the Lemma 5.10 enclosing branch), the combination argument of Section 6 builds one producible assembly below $h$ conflicting with every h-successful path, and its terminal extension below $h$ contradicts (T). The clearance replaces the printed estimate $2|U|(3m+1)+2m+3<Nm$ of footnote 15, which fails at $N=10|U|$ for small $|U|$ and $m$ once the seed is caged.
--
--   **Formalization Note** Both threshold forms (`MW17.Final.shapeFacts_false_of_wide_threshold` at $20(|U|+1)$ and `MW17.shapeFacts_false_of_printed_threshold` at $10|U|$, $|U|\ge2$) reduce to this node by integer arithmetic.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 and its proof in Sections 5-6 (pp. 23-42), with Lemma 5.8 and footnote 15 (p. 23) repaired; tile 142ce52f3, Tile/MW17/Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Blocks MW17

universe u v

namespace Final

/-- The combination proof needs only the shorter geometric clearance. -/
theorem shapeFacts_false_of_short_clearance {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : S.tileSet.card * (6 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m) : False := by sorry

end Final

end MW17
