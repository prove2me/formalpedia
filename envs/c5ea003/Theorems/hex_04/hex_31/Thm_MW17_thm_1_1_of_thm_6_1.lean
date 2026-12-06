-- Prove2me | Theorems.hex_04.hex_31.Thm_MW17_thm_1_1_of_thm_6_1
-- name    : MW17.thm_1_1_of_thm_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:24:55.964071+00:00
-- url     : https://prove2.me/theorems/04312c41-8ac2-4bf1-a6fb-cea30911c2b7
-- title:
--   Theorem 6.1 implies Theorem 1.1
-- statement:
--   Let $\mathcal T_N$ be the flipped-L systems (Definition 3.1). Equivalent productions under an $m$-block representation $R$ are as in Theorem 6.1. A planar **tile platform** $U$ is a glue strength function on a label type $L$ (with decidable equality) together with a finite set of tile types over $L$; a system **programs** $U$ at temperature $1$ if its glue function and tile set are those of $U$ and its temperature is $1$, its seed being arbitrary. $U$ is **pointwise universal** at temperature $1$ for a class $\mathcal C$ of planar systems if for every $\mathcal T\in\mathcal C$ there are a scale factor $m\ge1$, a system programming $U$ at temperature $1$ and an $m$-block representation under which it simulates $\mathcal T$ in the sense of Definition 2.4 of Meunier et al. (SODA 2014), the plane of $\mathcal T$ being the plane of the simulator. Let $\mathcal C^{\mathrm{fin}}_1$ be the class of planar aTAM systems of temperature $1$ with finite seed.
--
--   Assume the fixed-target form of Theorem 6.1 for simulator systems with labels in the universe of $L$:
--   $$\forall\,\mathcal S\ \forall\,N\ge 20(|S|+1)\ \forall\,m\ \forall\,R:\quad \neg\ \big(\mathcal S \text{ and } \mathcal T_N \text{ have equivalent productions under } R\big).$$
--   Then no planar tile platform $U$ over $L$ is pointwise universal at temperature $1$ for $\mathcal C^{\mathrm{fin}}_1$.
--
--   This is the paper's derivation of Theorem 1.1: simulation includes equivalent productions, so a platform that simulated $\mathcal T_N$ for $N\ge 20(|U|+1)$ would contradict Theorem 6.1.
--
--   **Formalization Note** Universe levels are explicit: platform and simulator labels live in universe $v$, the target class and the labels of $\mathcal T_N$ in universe $u$.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 33, derivation of Theorem 1.1 from Theorem 6.1 (mw17.txt lines 1755-1764); statement plan node CAP-B (reduction to CAP-A through W6 and W7)

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Reduction CAP-B ⇐ CAP-A + W6 + W7** (PLAN §1.2 "Derivation of 1.1 from 1.2"): the
fixed-target obstruction for simulator labels in universe `v` and targets in universe `u`
implies the goal for every platform with labels in universe `v`. -/
theorem thm_1_1_of_thm_6_1.{u, v}
    (h61 : ∀ {Label : Type v} [DecidableEq Label] (S : Tile.ATAM.System 2 Label),
      S.TemperatureOne → ∀ N : ℕ, 20 * (S.tileSet.card + 1) ≤ N → ∀ (m : ℕ+)
      (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
        (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))),
      ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
        S (FlippedL.system.{u} N))
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : Tile.Simulation.TilePlatform 2 SimulatorLabel) :
    ¬ Tile.Simulation.PointwiseUniversalAt platform 1
        (Tile.Blocks.SliceEmbedding.sameDimension 2)
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by sorry

end MW17
