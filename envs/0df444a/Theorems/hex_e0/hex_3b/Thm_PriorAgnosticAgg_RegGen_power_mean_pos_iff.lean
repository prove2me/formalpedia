-- Prove2me | Theorems.hex_e0.hex_3b.Thm_PriorAgnosticAgg_RegGen_power_mean_pos_iff
-- name    : PriorAgnosticAgg.RegGen_power_mean_pos_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:48:21.465861+00:00
-- url     : https://prove2.me/theorems/e03be1b9-6a89-55e3-9d69-6591026f0711
-- title:
--   Positive power means: $R_{\mathrm{Gen}}(M_p)=1/4$ iff $p\le4$
-- statement:
--   **Exact general-minimax range of the positive power means.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $p>0$ and the power mean
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p},$$
--   we have
--   $$R_{\mathrm{Gen}}(M_p)=\tfrac14\iff p\le4 .$$
--
--   So among positive power means, exactly those with exponent at most $4$ attain the general minimax value: from near-geometric means through the arithmetic, quadratic and cubic means up to the quartic mean. Every $M_p$ with $p>4$ strictly loses to the constant forecast $\tfrac12$ in the worst case.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_pos_iff (p : ℝ) (hp : 0 < p) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) ↔ p ≤ 4 := by sorry
end PriorAgnosticAgg
