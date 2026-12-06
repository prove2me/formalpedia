-- Prove2me | Theorems.hex_12.hex_9a.Thm_MW17_not_equivalentTerminalShapes_of_seed_terminal_clean
-- name    : MW17.not_equivalentTerminalShapes_of_seed_terminal_clean
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:30.075247+00:00
-- url     : https://prove2.me/theorems/129ac466-42fa-44b6-aee4-407e4968e5a5
-- title:
--   Theorem 6.1 (printed constant $10|U|$, repaired shape form): no equivalent terminal shapes with $\mathcal T_N$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Let $\mathcal S$ be a temperature-1 system, $N\ge 10\,|U|$, and $R$ an $m$-block representation such that
--
--   1. the represented seed has the support of the seed $\sigma_N$ of $\mathcal T_N$ (the single origin cell);
--   2. the seed of $\mathcal S$ maps cleanly under $R$;
--   3. every producible terminal assembly of $\mathcal S$ maps cleanly under $R$.
--
--   Then $\mathcal S$ does **not** have equivalent terminal shapes with $\mathcal T_N$ under $R$:
--
--   $$\{\operatorname{dom}R^*(\alpha)\mid\alpha\text{ producible terminal in }\mathcal S\}\neq\{\operatorname{dom}\beta\mid\beta\text{ producible terminal in }\mathcal T_N\}.$$
--
--   This is Theorem 6.1 of the paper at its printed constant, in the repaired fixed-target order (the system $\mathcal S$ is fixed first, then $N$, then the scale and the representation). Clean mapping (Section 2.2) still permits occupied blocks adjacent to represented ones (fuzz). The clean clauses are not in the printed statement, which is false without them in this order (a six-type latent-rail family has the printed seed and terminal domains for every $N$); they come from the first sentence of the printed proof.
--
--   **Formalization Note** On this platform the name `MW17.thm_6_1` is the production form at the threshold $20(|U|+1)$; the production-equivalence negation at $10|U|$ is `MW17.not_equivalentProductions_flippedL`, and the global-clean form is `MW17.not_printedShapeData_of_globalClean`. Target and simulator label universes are independent.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (p. 33) at the printed constant 10|U|, with Lemma 5.8 and footnote 15 (p. 23) repaired; tile 142ce52f3, Tile/MW17/CapA_Thm61.lean, Tile/MW17/Thm_MW17_ten.lean, Tile/MW17/Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- **Theorem 6.1**, fixed-target form (repaired shape statement, E3), at the printed threshold
`N ≥ 10 |S.tileSet|`: for every planar temperature-1 system `S`, every scale `m` and every valid
`m`-block representation `R`, if the represented seed has the support of the target seed and the seed
and every producible terminal assembly map cleanly, then the represented terminal supports differ from
the terminal supports of the flipped-L system `T_N`.  The printed statement omits the clean clauses and
is false.  The production-equivalence negation and the global-clean form are corollaries.
Target and simulator label universes are independent. -/
theorem not_equivalentTerminalShapes_of_seed_terminal_clean.{u, v}
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ EquivalentTerminalShapes S N m R := by sorry

end MW17
