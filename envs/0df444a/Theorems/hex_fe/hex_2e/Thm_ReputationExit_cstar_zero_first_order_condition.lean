-- Prove2me | Theorems.hex_fe.hex_2e.Thm_ReputationExit_cstar_zero_first_order_condition
-- name    : ReputationExit.cstar_zero_first_order_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:31:15.883071+00:00
-- url     : https://prove2.me/theorems/fe2e2257-af9e-53e7-859d-dae0267cafad
-- title:
--   First-order condition for $c^*\in c^*(0)$: $\kappa'(c^*)=\frac{p(\theta^*)(1-\kappa(c^*))}{(1+c^*)^2S(1-S)}$
-- statement:
--   This gives the first-order condition for the regime's limiting commitment posture $c^*\in c^*(0)$ of Luo, *Reputation in the Shadow of Exit* (Section 5.2, pp. 21–22).
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>0$, prior density $p$, and cost $\kappa$. The cost satisfies the standing assumptions of p. 19: $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. Assume Assumption 3 (p. 20) holds at every noise level $\varsigma\in(0,\varsigma_1)$. Let $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ be the set of limit commitment actions (p. 21).
--
--   **Statement.** Let $c^*\in c^*(0)$ with $c^*>0$, and suppose $\kappa$ is differentiable at $c^*$. Write $\theta^*=\frac1{1+c^*}$ for the risk-dominant threshold and $S=P(\theta\ge\theta^*)=\int_{\theta^*}^\infty p$ for the limit survival probability. Then
--
--   $$
--   \kappa'(c^*)=\frac{p(\theta^*)\,\big(1-\kappa(c^*)\big)}{(1+c^*)^2\,S\,(1-S)} .
--   $$
--
--   **Interpretation.** Raising the commitment posture $c$ lowers the risk-dominant threshold $\frac1{1+c}$ at rate $\frac1{(1+c)^2}$. That raises the per-period survival probability at rate $\frac{p(\theta^*)}{(1+c)^2}$. At an optimal posture, the marginal cost $\kappa'(c^*)$ equals this marginal survival gain, valued at $\frac{1-\kappa(c^*)}{S(1-S)}$. The condition pins down $c^*(0)$ through the primitives, as long as $c^*$ is positive. For instance, $c^*>0$ holds when $\kappa'(0)=0$ (footnote 22).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (c*(0) as the limit of the regime's optimal commitment postures); footnote 22, p. 22; Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22, under Assumption 3 (p. 20) at all small noise levels: every positive limit commitment action `c* ∈ c*(0)` at which κ is differentiable satisfies the first-order condition `κ'(c*) = p(θ*)(1-κ(c*)) / ((1+c*)² S(1-S))`, where `θ* = 1/(1+c*)` and `S = P(θ ≥ θ*)`. -/
theorem cstar_zero_first_order_condition (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (c : ℝ) (hc : c ∈ G.cstarZero) (hc0 : 0 < c) (k' : ℝ) (hk' : HasDerivAt G.kappa k' c) :
    k' = G.p (1 / (1 + c)) * (1 - G.kappa c) /
      ((1 + c) ^ 2 * ((∫ θ in Set.Ici (1 / (1 + c)), G.p θ) *
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ))) := by sorry

end ReputationExit
