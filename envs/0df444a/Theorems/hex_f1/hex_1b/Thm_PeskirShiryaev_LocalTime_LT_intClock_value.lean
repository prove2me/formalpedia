-- Prove2me | Theorems.hex_f1.hex_1b.Thm_PeskirShiryaev_LocalTime_LT_intClock_value
-- name    : PeskirShiryaev.LocalTime.LT.intClock_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:49.720984+00:00
-- url     : https://prove2.me/theorems/f11bef4d-087c-4200-be6a-d1c28fb2e314
-- title:
--   Value of an integral clock
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Let $K$ be an increasing clock, $h\ge0$ a nonnegative process, and fix $\omega$ such that $s\mapsto h_s(\omega)$ is $dK(\omega)$-integrable on every interval $(0,t]$. Then the integral clock $\int h\,dK$ has, at $\omega$, the value
--
--   $$
--   \Big(\textstyle\int h\,dK\Big)_t(\omega)=\int_{(0,t]}h_s(\omega)\,dK_s(\omega)\qquad\text{for all }t\ge0.
--   $$
--
--   This identifies the clock built from a density with the pathwise integral, which is how drift and quadratic-variation clocks such as $\int b(X_s)^+ds$ and $\int\sigma(X_s)^2ds$ are handled.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.intClock_value {Ω : Type*} [MeasurableSpace Ω]
    {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ h t ω)
    {ω : Ω} (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (t : ℝ≥0) : (intClock K h).value t ω = clockIntegral K h t ω := by sorry
