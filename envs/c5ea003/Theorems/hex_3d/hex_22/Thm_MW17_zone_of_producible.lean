-- Prove2me | Theorems.hex_3d.hex_22.Thm_MW17_zone_of_producible
-- name    : MW17.zone_of_producible
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:19:58.387974+00:00
-- url     : https://prove2.me/theorems/3d228b21-71f8-47d5-be37-2b6bc9c5652d
-- title:
--   Zone lemma: under equivalent productions with $\mathcal T_N$, every producible simulator tile lies in the simulation zone
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   Let $Z_{m,N}\subseteq\mathbb Z^2$ be the simulation zone of $\mathcal T_N$ at scale $m$:
--   $$Z_{m,N}=A\cup B\cup C,\quad A=[0,(N+2)m-1]\times[-m,2m-1],\quad B=[-m,-1]\times[0,m-1],\quad C=[Nm,(N+3)m-1]\times[0,\infty)$$
--   Then every tile of every producible assembly of $\mathcal S$ lies in the zone: for every producible assembly $\alpha$ of $\mathcal S$,
--   $$\operatorname{dom}\alpha\subseteq Z_{m,N}.$$
--
--   The zone consists of the blocks that represent the flipped-L shape $L_N$ and the blocks next to them that clean mapping allows. Every pumping argument of the paper ends with a producible path that leaves the zone; this lemma is what makes such a path contradict the simulation, and it confines all growth that later lemmas analyse. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 15, Figure 4.1 (simulation zone, mw17.txt lines 767-786) and p. 34, proof of Theorem 6.1 (Conclusion 1 of Lemma 5.10 contradicts the simulation, lines 1790-1794); statement plan node Z3 (rows Z2-Z4)

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Z3 / Z4** (PLAN §3 rows Z2-Z3; F r01 §3.3 Z3-Z4; MW17 Figure 4.1, L1790-1794): under the
fixed-target setup every tile of every producible simulator assembly lies in the physical
zone `A ∪ B ∪ C`. -/
theorem zone_of_producible.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α) (p : Pos) (hp : p ∈ α.1.support) :
    p ∈ simulationZone m N := by sorry

end MW17
