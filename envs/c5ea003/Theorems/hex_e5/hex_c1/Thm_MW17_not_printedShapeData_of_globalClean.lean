-- Prove2me | Theorems.hex_e5.hex_c1.Thm_MW17_not_printedShapeData_of_globalClean
-- name    : MW17.not_printedShapeData_of_globalClean
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:23.602755+00:00
-- url     : https://prove2.me/theorems/e5c155d3-231c-4003-be00-fa4bbe1448a3
-- title:
--   Theorem 6.1 at $10|U|$, global-clean form: the printed shape data cannot hold
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Let $\mathcal S$ be a temperature-1 system, $N\ge 10\,|U|$, and $R$ an $m$-block representation under which every producible assembly of $\mathcal S$ maps cleanly. Then the printed shape data of Theorem 6.1 cannot both hold:
--
--   $$\neg\Bigl(\operatorname{dom}R^*(\sigma)=\operatorname{dom}\sigma_N\ \wedge\ \{\operatorname{dom}R^*(\alpha)\mid\alpha\text{ producible terminal}\}=\{\operatorname{dom}\beta\mid\beta\text{ producible terminal in }\mathcal T_N\}\Bigr).$$
--
--   This is the corollary of `MW17.not_equivalentTerminalShapes_of_seed_terminal_clean` obtained by supplying the seed and terminal clean clauses from one global clean-mapping hypothesis on producible assemblies (the seed is producible).
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (p. 33) at the printed constant 10|U|, with Lemma 5.8 and footnote 15 (p. 23) repaired; tile 142ce52f3, Tile/MW17/CapA_Thm61.lean, Tile/MW17/Thm_MW17_ten.lean, Tile/MW17/Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- Corollary of `MW17.not_equivalentTerminalShapes_of_seed_terminal_clean`: the printed shape data
(seed shape match and equal terminal shapes) cannot hold at `10 |U|` when every producible simulator
assembly maps cleanly. -/
theorem not_printedShapeData_of_globalClean.{u, v}
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hclean : ∀ a : S.State, S.Producible a →
      R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ (SeedShapeMatches S N m R ∧ EquivalentTerminalShapes S N m R) := by sorry

end MW17
