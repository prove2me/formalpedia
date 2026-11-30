-- Prove2me | Theorems.hex_db.hex_f8.Thm_PeskirShiryaev_LocalTime_LT_clm_congr
-- name    : PeskirShiryaev.LocalTime.LT.clm_congr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:10.445241+00:00
-- url     : https://prove2.me/theorems/dbf838d7-a905-55e5-a0d2-72470f2b3519
-- title:
--   Indistinguishable modifications of continuous local martingales
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. A *continuous local martingale* is an adapted process, a.s. continuous and a.s. zero at time $0$, which is localised to martingales by a sequence of stopping times. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$.
--
--   If $M$ is a continuous local martingale and $N$ is an adapted process indistinguishable from $M$ ($P$-a.s. $M_t=N_t$ for all $t$), then $N$ is a continuous local martingale.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clm_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    [P.IsComplete]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M N : ℝ≥0 → Ω → ℝ} (hM : ContinuousLocalMartingale P ℱ M) (hNa : Adapted ℱ N)
    (h : ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω) : ContinuousLocalMartingale P ℱ N := by sorry
