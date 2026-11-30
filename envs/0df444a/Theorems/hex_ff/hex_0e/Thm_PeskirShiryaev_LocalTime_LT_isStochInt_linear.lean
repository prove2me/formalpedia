-- Prove2me | Theorems.hex_ff.hex_0e.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_linear
-- name    : PeskirShiryaev.LocalTime.LT.isStochInt_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:23.726716+00:00
-- url     : https://prove2.me/theorems/ff0e01f3-9b67-5a84-8d35-738f1ef4cc6a
-- title:
--   Linearity of the stochastic integral
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   If $J^1=\int H^1dM$ and $J^2=\int H^2dM$, where $H^1,H^2$ are bounded by continuous adapted envelopes, then for all $a,b\in\mathbb R$
--
--   $$
--   aJ^1+bJ^2=\int (aH^1+bH^2)\,dM .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.isStochInt_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H₁ H₂ J₁ J₂ K₁ K₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsStochInt P ℱ M Q H₁ J₁) (h₂ : IsStochInt P ℱ M Q H₂ J₂)
    (hK₁ : LocBddBy ℱ H₁ K₁) (hK₂ : LocBddBy ℱ H₂ K₂) (a b : ℝ) :
    IsStochInt P ℱ M Q (fun t ω => a * H₁ t ω + b * H₂ t ω)
      (fun t ω => a * J₁ t ω + b * J₂ t ω) := by sorry
