-- Prove2me | Theorems.hex_e7.hex_e6.Thm_PriorAgnosticAgg_Reg01_exp_mean_iff
-- name    : PriorAgnosticAgg.Reg01_exp_mean_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:12:13.901753+00:00
-- url     : https://prove2.me/theorems/e7e6d227-1f10-53fb-b66b-19ecc7b4b7f8
-- title:
--   $R_{\{0,1\}}(M_k)=\tfrac14$ iff $|k|\le6$ for exponential means
-- statement:
--   **Exact window for exponential means over known-state structures.** Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret of an aggregator $f$ over all information structures whose two state values are known to be $\theta_1=0$, $\theta_2=1$ (the setting of Sections 3 and 4). Its minimax value is $\tfrac14$, as for general structures. For $k\ne0$ let
--   $$M_k(x_1,x_2)=\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2$$
--   be the exponential mean. Then
--   $$R_{\{0,1\}}(M_k)=\tfrac14\iff|k|\le6 .$$
--
--   So restricting to known binary states does not enlarge the window $|k|\le6$ found for general structures: the parity structures that defeat $M_k$ for $|k|>6$ already have known states $\{0,1\}$.
-- source:
--   arXiv:2604.24517v2, Sections 3-4 (known binary states) and Corollary 4.2 (p. 18-19)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_exp_mean_iff (k : ℝ) (hk0 : k ≠ 0) :
    Reg.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k)
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ |k| ≤ 6 := by sorry
end PriorAgnosticAgg
