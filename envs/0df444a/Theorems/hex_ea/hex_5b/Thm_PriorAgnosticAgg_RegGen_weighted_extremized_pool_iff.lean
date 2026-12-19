-- Prove2me | Theorems.hex_ea.hex_5b.Thm_PriorAgnosticAgg_RegGen_weighted_extremized_pool_iff
-- name    : PriorAgnosticAgg.RegGen_weighted_extremized_pool_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:48:19.534687+00:00
-- url     : https://prove2.me/theorems/ea5bb247-3fb5-5eba-a025-854ea2361103
-- title:
--   Weighted extremized pool is minimax iff $k\le2$, for every weight
-- statement:
--   **Weighted extremized pools: complete classification.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   For a weight $w\in[0,1]$ and an exponent $k\ge0$ let
--   $$f_{w,k}(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},\qquad A=wx_1+(1-w)x_2 ,$$
--   which raises the odds of the weighted linear pool to the power $k$. For every $w\in[0,1]$ and every $k\ge0$,
--   $$R_{\mathrm{Gen}}(f_{w,k})=\tfrac14\iff k\le2 .$$
--
--   The robustness threshold of extremization therefore does not depend on how the two experts are weighted. This includes the single-expert extremes $w\in\{0,1\}$, and $w=\tfrac12$ recovers the classification for the simple average.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`), so $0^0=1$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_extremized_pool_iff :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => (w * x₁ + (1 - w) * x₂) ^ k /
          ((w * x₁ + (1 - w) * x₂) ^ k + (1 - (w * x₁ + (1 - w) * x₂)) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by sorry
end PriorAgnosticAgg
