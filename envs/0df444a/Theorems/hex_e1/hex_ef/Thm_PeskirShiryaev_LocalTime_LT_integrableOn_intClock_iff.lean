-- Prove2me | Theorems.hex_e1.hex_ef.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_intClock_iff
-- name    : PeskirShiryaev.LocalTime.LT.integrableOn_intClock_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:58.157855+00:00
-- url     : https://prove2.me/theorems/e1ef560c-09ad-5cfe-898c-9d5f6e8994e7
-- title:
--   Integrability against an integral clock
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Under the hypotheses of the chain rule (fixed $\omega$; $h\ge0$ measurable and locally $dK(\omega)$-integrable; $H$ measurable along the path), for every $t\ge0$: $H(\omega)$ is integrable on $(0,t]$ with respect to $d(\int h\,dK)(\omega)$ if and only if $h(\omega)H(\omega)$ is integrable on $(0,t]$ with respect to $dK(\omega)$.
--
--   Together with the chain rule this lets one move integrability questions from density clocks to the underlying clock.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.integrableOn_intClock_iff {Ω : Type*} [MeasurableSpace Ω]
    {K : IncreasingClock Ω} {h H : ℝ≥0 → Ω → ℝ}
    (hnn : ∀ t ω, 0 ≤ h t ω) {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (hhm : Measurable (fun s : ℝ => h s.toNNReal ω))
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) ((intClock K h).path ω).measure
      ↔ IntegrableOn (fun s : ℝ => h s.toNNReal ω * H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
          (K.path ω).measure := by sorry
