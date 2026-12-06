-- Prove2me | Theorems.hex_e7.hex_cc.Thm_MW17_thm_1_1
-- name    : MW17.thm_1_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:25:16.210209+00:00
-- url     : https://prove2.me/theorems/e7cc0f31-a42e-4184-b50d-604218ec5527
-- title:
--   Theorem 1.1 (Conjecture 1.4 of Meunier et al. 2014): no planar tile set is intrinsically universal at temperature 1 for planar temperature-1 systems
-- statement:
--   This is the main negative result of Meunier and Woods (STOC 2017), which settles Conjecture 1.4 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods (SODA 2014).
--
--   A planar **tile platform** $U$ is a glue strength function on a label type $L$ (with decidable equality) together with a finite set of planar tile types over $L$, each tile type carrying on each of its four sides either no glue or one label. A tile assembly system **programs** $U$ at temperature $1$ if its glue function and tile set are those of $U$ and its temperature is $1$; its finite seed is arbitrary. $U$ is **pointwise universal** at temperature $1$ for a class $\mathcal C$ of planar systems if for every $\mathcal T\in\mathcal C$ there are a scale factor $m\ge1$, a system $\mathcal S$ programming $U$ at temperature $1$ and an $m$-block representation $R$ under which $\mathcal S$ simulates $\mathcal T$ (Definition 2.4 of the 2014 paper: equivalent productions, $\mathcal T$ follows $\mathcal S$, and $\mathcal S$ models $\mathcal T$), the plane of $\mathcal T$ being the plane of $\mathcal S$. Let $\mathcal C^{\mathrm{fin}}_1$ be the class of all planar aTAM systems of temperature $1$ with finite seed.
--
--   For every planar tile platform $U$,
--   $$\neg\ \mathrm{PointwiseUniversal}\big(U,\ 1,\ \mathcal C^{\mathrm{fin}}_1\big).$$
--
--   Noncooperative (temperature-1) tile assembly in the plane therefore cannot simulate itself, whereas a three-dimensional temperature-1 tile set simulates all planar temperature-1 systems (Theorem 1.3 of the 2014 paper) and planar temperature-2 assembly has an intrinsically universal tile set.
--
--   **Formalization Note** Pointwise universality only asks that a simulation exist for each target, without a single algorithm computing seed and representation from the target; its negation is therefore at least as strong as the conjecture as printed. Tile types are determined by their glues, as in the companion mission's model. Target labels live in universe $u$ and platform labels in universe $v$.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 6, Theorem 1.1 (mw17.txt lines 253-255), restated p. 33 (lines 1755-1757); P.-É. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, https://arxiv.org/abs/1304.1679, p. 4, Conjecture 1.4; statement plan node CAP-B

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Goal** (plan node CAP-B, PLAN §1.1 lines 431-454; MW17 Theorem 1.1, T1IU Conjecture 1.4).
No planar tile platform is pointwise intrinsically universal at temperature 1 for the class of
all planar temperature-1 aTAM systems with finite seed (identity slice, scale free). -/
theorem thm_1_1.{u, v} {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : Tile.Simulation.TilePlatform 2 SimulatorLabel) :
    ¬ Tile.Simulation.PointwiseUniversalAt platform 1
        (Tile.Blocks.SliceEmbedding.sameDimension 2)
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by sorry

end MW17
