-- Prove2me | Theorems.hex_e5.hex_a0.Thm_AvramDividend_BailOut_double_barrier_exists_pos
-- name    : AvramDividend.BailOut.double_barrier_exists_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:13.29559+00:00
-- url     : https://prove2.me/theorems/e5a083e1-b854-5122-afd3-c1a6482d5c5b
-- title:
--   Existence of the double-barrier strategy $\bar\pi_{0,a}$, $a>0$
-- statement:
--   Existence of the double-barrier strategy for a positive upper barrier.
--
--   Let $X$ be a spectrally negative Lévy process on a filtered probability space satisfying the usual conditions, let $a>0$ and $x\ge0$. Then there is a policy $\bar\pi=(L,R)$ (nondecreasing adapted paths with $L_0=R_0=0$, $L$ left-continuous, $R$ right-continuous) which almost surely solves the two-sided Skorokhod problem on $[0,a]$ for the path $x+X$: the risk process $V_t=x+X_t-L_t+R_t$ satisfies $V_t\in[0,a]$ for $t>0$ and $V_{t+}\in[0,a]$ for $t\ge0$, $dL$ is carried by $\{t: V_{t+}=a\}$, $dR$ by $\{t:V_{t+}=0\}$, and $dL\perp dR$.
--
--   This is the strategy $\bar\pi_{0,a}$ of pp. 4 and 10–11: pay out or inject the minimal amount of capital that keeps the risk process between $0$ and $a$ (including the initial lump sum $(x-a)^+$).
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, pp. 4, 10-11

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem double_barrier_exists_pos {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) :
    ∃ π : Policy Ω, IsDoubleBarrier Lv a x π := by sorry

end AvramDividend.BailOut
