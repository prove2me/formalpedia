-- Prove2me | Theorems.hex_df.hex_16.Thm_PriorAgnosticAgg_RegGen_linear_extremization_iff
-- name    : PriorAgnosticAgg.RegGen_linear_extremization_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:18:12.365776+00:00
-- url     : https://prove2.me/theorems/df16d719-fb43-5be9-958f-cd3b921cdaed
-- title:
--   Clipped stretch $\tfrac12+s(A-\tfrac12)$ of the average is minimax iff $s\le2$
-- statement:
--   **Clipped linear extremization of the average: exact threshold.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For a slope $s\ge0$, let
--   $$f_s(x_1,x_2)=\min\Bigl\{1,\ \max\Bigl\{0,\ \tfrac12+s\Bigl(\tfrac{x_1+x_2}2-\tfrac12\Bigr)\Bigr\}\Bigr\},$$
--   which stretches the average forecast away from $\tfrac12$ by the factor $s$ and clips the result to $[0,1]$. Then
--   $$R_{\mathrm{Gen}}(f_s)=\tfrac14\iff s\le2 .$$
--
--   The family runs through the trivial forecast $\tfrac12$ ($s=0$), the simple average ($s=1$), and the most aggressive minimax profile $\min\{1,\max\{0,x_1+x_2-\tfrac12\}\}$ ($s=2$). Every stretch factor up to $2$ is exactly minimax and every larger one is not, which matches the threshold $k=2$ for log-odds extremization.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_linear_extremization_iff :
    ∀ s : ℝ, 0 ≤ s →
      (RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((x₁ + x₂) / 2 - 1 / 2))))
        = ((1 / 4 : ℝ) : EReal) ↔ s ≤ 2) := by sorry
end PriorAgnosticAgg
