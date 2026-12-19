-- Prove2me | Theorems.hex_f9.hex_0a.Thm_PriorAgnosticAgg_RegBO_baselines_ge
-- name    : PriorAgnosticAgg.RegBO_baselines_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:59.928216+00:00
-- url     : https://prove2.me/theorems/f90a6296-36f0-5545-aa2e-2d10adccbef3
-- title:
--   Baselines on Blackwell-ordered structures: AP, HP, Kong $\ge0.0249>R_{\mathrm{BO}}(f_{\mathrm{pre}})$
-- statement:
--   **The baseline aggregators on Blackwell-ordered structures.** Let $R_{\mathrm{CI}\cap\mathrm{BO}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast over all state spaces, priors and information structures that are both conditionally independent and Blackwell-ordered. Let $R_{\mathrm{BO}}(f)$ be the same over all Blackwell-ordered structures. For the baselines of Tables 2 and 4:
--
--   1. Average Prior, $f_{\mathrm{AP}}=g(\tfrac{x_1+x_2}2,x_1,x_2)$: $R_{\mathrm{CI}\cap\mathrm{BO}}(f_{\mathrm{AP}})\ge0.02599$;
--   2. Heuristic Prior, $f_{\mathrm{HP}}=g(\hat p,x_1,x_2)$ with $\hat p=0.49(x_1+x_2)+0.02\cdot\mathbb 1[x_1+x_2>1]$: $R_{\mathrm{CI}\cap\mathrm{BO}}(f_{\mathrm{HP}})\ge0.02498$;
--   3. Kong et al., Eq. (7), $f^{\hat\lambda}_{\mathrm{ap}}$ with $\hat\mu=\tfrac{x_1+x_2}2$, for every $\hat\lambda\le1$: $R_{\mathrm{CI}\cap\mathrm{BO}}(f^{\hat\lambda}_{\mathrm{ap}})\ge0.02599$;
--
--   whereas
--   $$R_{\mathrm{BO}}(f_{\mathrm{pre}})\le\frac{5\sqrt5-11}8<0.02498 .$$
--   Here $g(\mu,x_1,x_2)=\frac{(1-\mu)x_1x_2}{(1-\mu)x_1x_2+\mu(1-x_1)(1-x_2)}$.
--
--   Hence none of these baselines is minimax-optimal on Blackwell-ordered structures, even restricted to conditionally independent ones; the optimum is attained by $f_{\mathrm{pre}}$ (Corollary 4.1). Numerically, the Blackwell-ordered worst cases of these baselines coincide with their known-state values: about $0.0260$ (Average Prior), $0.02499$ (Heuristic Prior) and $0.02976$ (Kong, $\hat\lambda=0.8$). The last is the figure printed for Kong in Table 2.
--
--   **Formalization Note** The aggregators are written as the same Lean lambdas used in the platform's known-state lower bounds (Lean's $0/0=0$ at degenerate reports; real powers for Kong). `Reg f (fun I => I.IsCI ∧ I.IsBlackwellOrdered)` and `RegBO` are valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Tables 2 and 4 (Average Prior, Heuristic Prior, Kong et al. 2024 baselines), Corollary 4.1 (Blackwell-ordered minimax value (5*sqrt5-11)/8 attained by f_pre)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
universe u

namespace PriorAgnosticAgg
theorem RegBO_baselines_ge :
    ((2599 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
    ((2498 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
    (∀ l : ℝ, l ≤ 1 → ((2599 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.IsBlackwellOrdered)) ∧
    RegBO.{u} fPre < ((2498 / 100000 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
