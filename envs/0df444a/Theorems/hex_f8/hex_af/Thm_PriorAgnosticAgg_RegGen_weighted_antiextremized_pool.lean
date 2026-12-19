-- Prove2me | Theorems.hex_f8.hex_af.Thm_PriorAgnosticAgg_RegGen_weighted_antiextremized_pool
-- name    : PriorAgnosticAgg.RegGen_weighted_antiextremized_pool
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:39:40.260051+00:00
-- url     : https://prove2.me/theorems/f8af5fb2-5231-5fbb-9911-d3164b63a329
-- title:
--   Weighted shrunk pools are minimax ($0\le k\le1$, any weight)
-- statement:
--   **Weighted shrunk pools are minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Every minimax $f$ satisfies the diagonal band $\bigl(f(x,x)-x\bigr)^2\le\bigl(x-\tfrac12\bigr)^2$ on $(0,1)$.
--
--   For a weight $w\in[0,1]$ and an exponent $k\ge0$ let
--   $$f_{w,k}(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},\qquad A=w x_1+(1-w)x_2 .$$
--   For every $w\in[0,1]$ and every $0\le k\le1$,
--   $$R_{\mathrm{Gen}}(f_{w,k})=\tfrac14 .$$
--
--   Shrinking any weighted average toward $\tfrac12$ in log-odds keeps the aggregator minimax, whatever the weights. The case $k=1$ is the weighted linear pool.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`), so $0^0=1$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_antiextremized_pool :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => (w * x₁ + (1 - w) * x₂) ^ k /
          ((w * x₁ + (1 - w) * x₂) ^ k + (1 - (w * x₁ + (1 - w) * x₂)) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
