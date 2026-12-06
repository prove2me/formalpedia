-- Prove2me | Theorems.hex_ef.hex_15.Thm_MW17_thm_6_1_of_blocker
-- name    : MW17.thm_6_1_of_blocker
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:23:41.081864+00:00
-- url     : https://prove2.me/theorems/ef15cc61-5159-47a1-a814-6e6775fe03d7
-- title:
--   Theorem 6.1 from the blocking assembly: a producible assembly below $h$ that blocks every $h$-successful path contradicts the simulation
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   A path is **$h$-successful** if it grows from the seed of $\mathcal S$ and its last tile is its only tile at height $y=h$; a path **conflicts** with an assembly $\alpha$ if at some position occupied by $\alpha$ it places a tile type different from the one of $\alpha$.
--
--   Then no producible assembly of $\mathcal S$ avoids height $h$ and blocks every $h$-successful path:
--   $$\neg\,\exists\,\alpha\in\mathcal A[\mathcal S]:\qquad \Big(\forall p\in\operatorname{dom}\alpha,\ y(p)\ne h\Big)\ \wedge\ \Big(\forall P\ h\text{-successful},\ P\ \text{conflicts with}\ \alpha\Big).$$
--
--   Together with the Section 6 blocking assembly, this gives Theorem 6.1. It is the terminal extension lemma followed by the statement that no producible terminal assembly lies below $h$; the zone lemma is not needed here. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, pp. 34 and 36, proof of Theorem 6.1, final step (mw17.txt lines 1777-1784 and 1903-1907); statement plan node CAP-A (reduction to GB4 through TERM1 and TERM2)

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Reduction of CAP-A to GB4** (PLAN §3 row CAP-A; F r01 §3.10 G5-G7): under the fixed-target
setup, a producible assembly with no tile at height `h = 10m` that conflicts with every h-successful
path is impossible.  This is TERM1 (a low terminal extension) followed by TERM2 (no low terminal
assembly), applied to GB4's output; Z3 is not a premise. -/
theorem thm_6_1_of_blocker.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    False := by sorry

end MW17
