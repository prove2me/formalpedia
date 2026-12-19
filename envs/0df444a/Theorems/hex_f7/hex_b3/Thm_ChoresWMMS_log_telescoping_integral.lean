-- Prove2me | Theorems.hex_f7.hex_b3.Thm_ChoresWMMS_log_telescoping_integral
-- name    : ChoresWMMS.log_telescoping_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:57:50.826096+00:00
-- url     : https://prove2.me/theorems/f7b349f3-4521-58f3-b1ba-223bc891772b
-- title:
--   Logarithmic telescoping: $\int_0^\infty (F(t)-F(st))\,dt/t = L\ln s$ (eq. (14))
-- statement:
--   This is the logarithmic telescoping identity used in the multiscale WMMS analysis, a Frullani-type integral.
--
--   Let $F:\mathbb R\to\mathbb R$ be nonincreasing on $(0,\infty)$, with $F(t)\to L$ as $t\downarrow 0$, and suppose $F(t)=0$ for all $t\ge T_0$ for some $T_0>0$. Then for every $s\ge 1$ the function $t\mapsto (F(t)-F(st))/t$ is integrable on $(0,\infty)$ and
--   $$
--   \int_0^\infty \bigl(F(t)-F(st)\bigr)\,\frac{dt}{t}\;=\;L\,\ln s .
--   $$
--
--   In the source this is equation (14), applied to $F_\rho(t)=E(\rho t\,\omega(t))$, where $E$ is the upper-tail excess of the dual prices and $\omega$ the threshold profile of the dual multipliers. That $F_\rho$ is nonincreasing, tends to the total price $P$ as $t\downarrow0$, and vanishes for large $t$ is what the source records before Lemma 4.7. The identity is combined with equation (15) and the pointwise packing inequality (13) to prove the all-scale inequality (12).
--
--   **Formalization Note** The integral is the Lebesgue (Bochner) integral over $(0,\infty)$, and integrability is part of the conclusion. Only monotonicity on $(0,\infty)$, the one-sided limit at $0$ and eventual vanishing are assumed.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.1.4, proof of Lemma 4.7, eq. (14), p. 9; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

open MeasureTheory Filter Topology Set

theorem log_telescoping_integral (f : ℝ → ℝ) (L T₀ s : ℝ) (hf : AntitoneOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hT₀ : 0 < T₀) (hzero : ∀ t, T₀ ≤ t → f t = 0)
    (hs : 1 ≤ s) :
    IntegrableOn (fun t => (f t - f (s * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi 0, (f t - f (s * t)) / t = L * Real.log s := by sorry

end ChoresWMMS
