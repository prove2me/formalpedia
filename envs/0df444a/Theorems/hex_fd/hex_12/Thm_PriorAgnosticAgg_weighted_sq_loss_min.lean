-- Prove2me | Theorems.hex_fd.hex_12.Thm_PriorAgnosticAgg_weighted_sq_loss_min
-- name    : PriorAgnosticAgg.weighted_sq_loss_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:24:09.657633+00:00
-- url     : https://prove2.me/theorems/fd124c03-110d-5053-abb4-ea9ecde2b2e6
-- title:
--   Best response to a two-point adversary: $f^*=\frac{w_Aa+w_Bb}{w_A+w_B}$ with loss $\frac{w_Aw_B(a-b)^2}{w_A+w_B}$
-- statement:
--   This is the aggregator's best response to a known mixed adversary in the proof of Theorem 3.4 (and of Theorem 5.1).
--
--   Fix a report profile $x$. Suppose it occurs with probability $w_A\ge0$ under structure $\pi_A\circ\pi_A$, where the omniscient forecast is $a$, and with probability $w_B\ge0$ under $\pi_B\circ\pi_B$, where the omniscient forecast is $b$, and $w_A+w_B>0$. An aggregator who knows the adversary's mixing rule chooses a single forecast $c$ for this profile, incurring weighted squared loss $w_A(c-a)^2+w_B(c-b)^2$. Then:
--   1. for every $c\in\mathbb R$,
--   $$w_A(c-a)^2+w_B(c-b)^2\ \ge\ \frac{w_Aw_B\,(a-b)^2}{w_A+w_B};$$
--   2. equality holds at
--   $$f^*(x)=c^*=\frac{w_A\,a+w_B\,b}{w_A+w_B}.$$
--
--   Item 2 is the source's formula $f^*(x)=\frac{\Pr_{\pi_A\circ\pi_A}[x]\,f^{\mathrm{Bayes}}_{\pi_A\circ\pi_A}(x)+\Pr_{\pi_B\circ\pi_B}[x]\,f^{\mathrm{Bayes}}_{\pi_B\circ\pi_B}(x)}{\Pr_{\pi_A\circ\pi_A}[x]+\Pr_{\pi_B\circ\pi_B}[x]}$. Item 1 shows that this choice is optimal profile by profile. Summing the minimal values over profiles gives the lower bounds $\tfrac{31}{1326}$ (Theorem 3.4) and $\tfrac{5\sqrt5-11}{8}$ (Theorem 5.1).
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.4, formula for f*(x), p. 15 (also used in the proof of Theorem 5.1, p. 22)

import Mathlib

namespace PriorAgnosticAgg
theorem weighted_sq_loss_min (wA wB a b : ℝ) (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hpos : 0 < wA + wB) :
    (∀ c : ℝ, wA * wB * (a - b) ^ 2 / (wA + wB) ≤ wA * (c - a) ^ 2 + wB * (c - b) ^ 2) ∧
    wA * ((wA * a + wB * b) / (wA + wB) - a) ^ 2 + wB * ((wA * a + wB * b) / (wA + wB) - b) ^ 2
      = wA * wB * (a - b) ^ 2 / (wA + wB) := by sorry
end PriorAgnosticAgg
