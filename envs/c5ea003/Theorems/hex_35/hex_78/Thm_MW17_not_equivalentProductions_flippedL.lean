-- Prove2me | Theorems.hex_35.hex_78.Thm_MW17_not_equivalentProductions_flippedL
-- name    : MW17.not_equivalentProductions_flippedL
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:42.376174+00:00
-- url     : https://prove2.me/theorems/35784ff4-4174-4ea5-a6ba-22a1c2d66686
-- title:
--   Theorem 6.1 at the printed constant $10|U|$: no equivalent productions with the flipped L $\mathcal T_N$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. For every planar temperature-1 system $\mathcal S$, every $N\ge 10\,|U|$, every scale $m$ and every $m$-block representation $R$, $\mathcal S$ does **not** have equivalent productions with the flipped-L system $\mathcal T_N$ under $R$ (same-dimension slice embedding):
--
--   $$\neg\,\mathrm{EquivalentProductions}(R,\mathcal S,\mathcal T_N).$$
--
--   Equivalent productions (Section 2.2) include clean mapping of every producible assembly and imply the printed shape data (the represented seed and the represented terminal supports agree with those of $\mathcal T_N$), so this follows from `MW17.not_printedShapeData_of_globalClean`. It is the fixed-target form of Theorem 6.1 with the printed constant; the platform node `MW17.thm_6_1` is the same statement at the wider threshold $20(|U|+1)$, which this one implies.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (p. 33) at the printed constant 10|U|, with Lemma 5.8 and footnote 15 (p. 23) repaired; tile 142ce52f3, Tile/MW17/CapA_Thm61.lean, Tile/MW17/Thm_MW17_ten.lean, Tile/MW17/Lemmas/Thm61Core.lean.

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- Corollary of `MW17.not_equivalentTerminalShapes_of_seed_terminal_clean`: fixed-target
production-equivalence form with the printed `10 |U|` threshold.  `EquivalentProductions` carries the
clean mapping and (bridge) the printed shape data, so no clean clause appears among the hypotheses. -/
theorem not_equivalentProductions_flippedL.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))) :
    ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) := by sorry

end MW17
