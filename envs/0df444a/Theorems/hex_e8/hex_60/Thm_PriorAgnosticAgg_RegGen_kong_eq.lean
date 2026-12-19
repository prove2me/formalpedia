-- Prove2me | Theorems.hex_e8.hex_60.Thm_PriorAgnosticAgg_RegGen_kong_eq
-- name    : PriorAgnosticAgg.RegGen_kong_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:17:24.801834+00:00
-- url     : https://prove2.me/theorems/e8602e76-e865-5e7c-ba4c-732aafa782b8
-- title:
--   $R_{\mathrm{Gen}}(f^{\hat\lambda}_{\mathrm{ap}})=1/4$ for $\tfrac12\le\hat\lambda\le1$ (Kong et al.)
-- statement:
--   **Kong et al.'s aggregator is minimax-optimal on general information structures for $\hat\lambda\in[\tfrac12,1]$.** For reports $x_1,x_2\in[0,1]$ let $\hat\mu=\frac{x_1+x_2}{2}$ and
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)},$$
--   the aggregator of Eqn. (7) (Kong et al. 2024), with the natural boundary value $f(1,1)=1$. Let $R_{\mathrm{Gen}}(f)$ be its worst-case expected squared regret over all binary-state information structures, with no independence assumption (Section 4.2). Then for every $\hat\lambda\in[\tfrac12,1]$,
--   $$R_{\mathrm{Gen}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)=\frac14 ,$$
--   the minimax value of Corollary 4.2. This includes the tuned value $\hat\lambda=0.8$ of Table 2. The endpoints are naive Bayes ($\hat\lambda=\tfrac12$) and the Average-Prior rule ($\hat\lambda=1$).
--
--   **Formalization Note** The power is `Real.rpow`. Without the convention $f(1,1)=1$, for $\hat\lambda>\tfrac12$ Lean's `0^b = 0` and `0/0 = 0` would make the formula output $0$ at the profile $(1,1)$; on an instance where both experts are fully informed and the state is high with probability $\tfrac12$, the regret would then be $\tfrac12$.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) and Table 2 (Kong et al. 2024 aggregator, lambda = 0.8), Section 4.2 and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_kong_eq (l : ℝ) (hl : l ∈ Set.Icc (1 / 2 : ℝ) 1) :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
