-- Prove2me | Theorems.hex_fb.hex_65.Thm_PriorAgnosticAgg_integral_le_of_two_point
-- name    : PriorAgnosticAgg.integral_le_of_two_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:39:18.260434+00:00
-- url     : https://prove2.me/theorems/fb65739b-6476-5409-b767-25e7fa5eee3e
-- title:
--   Mean-$\lambda$ laws on $[0,1]$: linear functionals are maximized at two-point laws
-- statement:
--   Let $P$ be a probability measure on $[0,1]$ with mean $\int p\,P(dp)=\lambda\in(0,1)$, and let $k$ be $P$-integrable. If every two-point mixture with mean $\lambda$ has $k$-average at most $c$, i.e.
--   $$\alpha\,k(a)+(1-\alpha)\,k(b)\le c\qquad\text{whenever }\alpha,a,b\in[0,1],\ \alpha a+(1-\alpha)b=\lambda,$$
--   then
--   $$\int_0^1 k(p)\,P(dp)\le c .$$
--
--   In other words, the supremum of the linear functional $P\mapsto\int k\,dP$ over the convex set $K(\lambda)$ of mean-$\lambda$ probability measures on $[0,1]$ equals its supremum over the subset $K_2(\lambda)$ of measures supported on at most two points. The paper uses this extreme-point fact in the proof of Eqn. (6).
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3 / Eqn. (6), pp. 10-11: 'every extreme point of the set K(lambda_2) must be supported on at most two points', hence sup over K(lambda_2) = sup over K_2(lambda_2)

import Mathlib

open MeasureTheory Set

namespace PriorAgnosticAgg
theorem integral_le_of_two_point (k : ℝ → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p ∈ Icc (0:ℝ) 1) (lam c : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hmean : ∫ p, p ∂P = lam) (hk : Integrable k P)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∫ p, k p ∂P ≤ c := by sorry
end PriorAgnosticAgg
