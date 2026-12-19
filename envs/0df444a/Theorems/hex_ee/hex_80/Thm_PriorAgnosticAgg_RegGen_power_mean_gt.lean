-- Prove2me | Theorems.hex_ee.hex_80.Thm_PriorAgnosticAgg_RegGen_power_mean_gt
-- name    : PriorAgnosticAgg.RegGen_power_mean_gt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:10:16.737695+00:00
-- url     : https://prove2.me/theorems/ee80002c-6c64-5563-84d0-9fba5b8a5f0b
-- title:
--   Power means $M_p$ with $p\ge5$ or $p\le-3$ are not general-minimax
-- statement:
--   **Power means with exponent $p\ge5$ or $p\le-3$ are not general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For the power mean
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p},$$
--   we have
--   $$R_{\mathrm{Gen}}(M_p)>\tfrac14\qquad\text{whenever } p\ge5 \text{ or } p\le-3 .$$
--
--   This complements the positive results: $R_{\mathrm{Gen}}(M_p)=\tfrac14$ is proved for $p\in[-1,3]$ (power means between the harmonic and quadratic means, and between the arithmetic and cubic means). The witnesses are four-point parity structures. Optimizing over them shows that power means lose for every $p>4$ and every $p<-2$, and grid linear programs suggest that $M_p$ is general-minimax exactly for $p\in[-2,4]$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`). For negative $p$, Lean evaluates $0^p$ as $0$; the witnesses only use reports in $(0,1)$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_gt (p : ℝ) (hp : 5 ≤ p ∨ p ≤ -3) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) := by sorry
end PriorAgnosticAgg
