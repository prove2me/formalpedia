-- Prove2me | Theorems.hex_5e.hex_57.Thm_MW17_section6_blocker
-- name    : MW17.section6_blocker
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:22:31.947275+00:00
-- url     : https://prove2.me/theorems/5e57be59-c6a2-448c-89e7-2a841e0134f9
-- title:
--   Section 6: one producible assembly with no tile at height $h$ conflicts with every $h$-successful path
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   A path is **$h$-successful** if it grows from the seed of $\mathcal S$ and its last tile is its only tile at height $y=h$; a path **conflicts** with an assembly $\alpha$ if at some position occupied by $\alpha$ it places a tile type different from the one of $\alpha$.
--
--   Then there is a producible assembly $\alpha$ of $\mathcal S$ with no tile at height $h$ that conflicts with every $h$-successful path of $\mathcal S$:
--   $$\exists\,\alpha\in\mathcal A[\mathcal S]:\qquad \forall p\in\operatorname{dom}\alpha,\ y(p)\ne h,\qquad \forall P\ h\text{-successful},\ P\ \text{conflicts with}\ \alpha.$$
--
--   This is the central step of the proof of Theorem 6.1. Blocking each $h$-successful path separately (Theorem 5.11) does not suffice, because branches built for different paths can cut each other and need not grow in one assembly; the paper orders the $h$-successful paths and adds one branch at a time. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Section 6, proof of Theorem 6.1, pp. 34-36 (the assembly $\alpha_{H-1}$, mw17.txt lines 1777-1794 and 1903-1918); statement plan node GB4

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Section 6 blocking assembly** (PLAN §3 row GB4, the open node; F r01 §3.10 G5; MW17
L1903-1918): under the fixed-target setup there is a producible assembly with no tile at height
`h = 10m` that conflicts with every h-successful path. -/
theorem section6_blocker.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 := by sorry

end MW17
