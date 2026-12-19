-- Prove2me | Theorems.hex_dd.hex_c1.Thm_PriorAgnosticAgg_RegGen_extremized_pool_iff_all
-- name    : PriorAgnosticAgg.RegGen_extremized_pool_iff_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:13.707227+00:00
-- url     : https://prove2.me/theorems/ddc155c6-040e-5424-8945-2fe60301aa8f
-- title:
--   Extremized pool $t_k$ is minimax iff $k\le2$ (all $k\ge0$)
-- statement:
--   **Complete classification of extremized pools of the average.** For an exponent $k\ge0$ let
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},\qquad A=\frac{x_1+x_2}2 ,$$
--   and let $R_{\mathrm{Gen}}$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2), whose minimax value is $\tfrac14$ (Corollary 4.2). Then for every $k\ge0$,
--   $$R_{\mathrm{Gen}}(t_k)=\tfrac14\iff k\le2 .$$
--
--   Extremizing the average (raising the odds ratio to a power $k$) therefore keeps minimax robustness up to $k=2$ and loses it for every $k>2$. This completes the earlier classification, which covered $k\ge\tfrac15$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`).
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_extremized_pool_iff_all :
    ∀ k : ℝ, 0 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by sorry
end PriorAgnosticAgg
