-- Prove2me | Theorems.hex_d3.hex_e7.Thm_MW17_term2_no_low_terminal
-- name    : MW17.term2_no_low_terminal
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:23:22.94201+00:00
-- url     : https://prove2.me/theorems/d3e7cc7e-2cfe-4508-95f6-3600067c673d
-- title:
--   No producible terminal simulator assembly lies entirely below height $h$
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   Then every producible terminal assembly $\beta$ of $\mathcal S$ has a tile at height at least $h$:
--   $$\forall\,\beta\in\mathcal A_\square[\mathcal S]\quad \exists\,p\in\operatorname{dom}\beta:\ y(p)\ge h,$$
--   where $\mathcal A_\square[\mathcal S]$ is the set of producible terminal assemblies of $\mathcal S$.
--
--   The terminal assemblies of $\mathcal S$ represent, under $R$, the unique terminal assembly of $\mathcal T_N$, whose column reaches every height; an assembly below $h$ cannot represent it. This is the second half of the closing argument of Theorem 6.1. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 34, proof of Theorem 6.1 (terminal assemblies of the simulator must represent the flipped-L shape, mw17.txt lines 1777-1784); statement plan node TERM2

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **TERM2** (PLAN §3 row TERM2; F r01 §3.10 G7): under the fixed-target setup no producible
terminal simulator assembly lies entirely below height `h = 10m`. -/
theorem term2_no_low_terminal.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (β : S.State) (hβ : S.Producible β) (hterm : S.Terminal β) :
    ∃ p ∈ β.1.support, hHeight m ≤ p 1 := by sorry

end MW17
