-- Prove2me | Theorems.hex_fd.hex_ff.Thm_PriorAgnosticAgg_Reg01_kong_eq_quarter_iff
-- name    : PriorAgnosticAgg.Reg01_kong_eq_quarter_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:02:44.199825+00:00
-- url     : https://prove2.me/theorems/fdffc3a6-b34c-5295-8a64-838068e9cd07
-- title:
--   Kong aggregator, states $\{0,1\}$: $\mathrm{Reg}=1/4$ iff $\hat\lambda\ge1/2$
-- statement:
--   **Kong et al. aggregators with known states $\{0,1\}$: exact minimax range.** Fix $\Theta=\{0,1\}$ and allow arbitrary information structures. Let $\mathrm{Reg}_{\{0,1\}}(f)$ be the worst-case regret over this class; every $f$ has $\mathrm{Reg}_{\{0,1\}}(f)\ge\tfrac14$ (Corollary 4.2's hard instance uses $\Theta=\{0,1\}$).
--
--   For a parameter $\hat\lambda\le1$, let $\mathrm{Kong}_{\hat\lambda}$ be the aggregator of Kong et al. (2024) in Eq. (7) of the source, with prior proxy the arithmetic mean. Writing $\bar x=(x_1+x_2)/2$,
--   $$\mathrm{Kong}_{\hat\lambda}(x_1,x_2)=\frac{(1-\bar x)^{2\hat\lambda-1}x_1x_2}{(1-\bar x)^{2\hat\lambda-1}x_1x_2+\bar x^{\,2\hat\lambda-1}(1-x_1)(1-x_2)},$$
--   with $\mathrm{Kong}_{\hat\lambda}(1,1)=1$. Then
--   $$\mathrm{Reg}_{\{0,1\}}(\mathrm{Kong}_{\hat\lambda})=\tfrac14\iff\hat\lambda\ge\tfrac12 .$$
--
--   The range of $\hat\lambda$ for which this aggregator is as robust as the trivial forecast on general structures is therefore unchanged when the states are fixed to $\{0,1\}$.
--
--   **Formalization Note.** $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`. Lean's real power `^` is `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 3.2, Eq. (7) (p. 13, aggregator family of Kong et al. 2024) and Corollary 4.2 (p. 18-19, general structures, minimax 1/4, lower bound with Theta = {0,1})

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_kong_eq_quarter_iff (l : ℝ) (hl : l ≤ 1) :
    Reg.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 4 : ℝ) : EReal) ↔ 1 / 2 ≤ l := by sorry
end PriorAgnosticAgg
