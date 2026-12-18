-- Prove2me | Theorems.hex_f0.hex_32.Thm_PriorAgnosticAgg_binRegret_known_marginal_01_zero
-- name    : PriorAgnosticAgg.binRegret_known_marginal_01_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:11:07.831843+00:00
-- url     : https://prove2.me/theorems/f03234cf-fa33-5f4d-9ccf-6c31e131afb6
-- title:
--   Known state space $\{0,1\}$ plus known marginals: the Bayesian formula has zero regret
-- statement:
--   Fix the known state space $\Theta=\{0,1\}$ and a prior $\lambda=\Pr[\theta=1]\in(0,1)$, which is also the prior mean $\mu$. Let
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}$$
--   be the Bayesian formula evaluated at the true prior mean. For all binary-signal probabilities $u_i,v_i\in[0,1]$, the regret of $g(\lambda,\cdot,\cdot)$ on the conditionally independent binary-signal structure vanishes:
--   $$L\big(g(\lambda,\cdot,\cdot)\mid\{0,1\},\pi\big)=0 .$$
--
--   This makes precise the remark at the start of Section 5. With a fixed and known state space $\{0,1\}$, the marginal forecast distributions reveal the prior mean through Bayes plausibility. Under conditional independence the omniscient forecast depends on the information structure only through that prior mean (Eqn. (1)), so the aggregation problem becomes trivial. The difficulty in Section 5 therefore comes entirely from not knowing the state space.
--
--   **Formalization Note** The open interval $0<\lambda<1$ excludes degenerate priors. Signal profiles of probability zero contribute nothing, by Lean's convention $x/0=0$ in `wavg`.
-- source:
--   arXiv:2604.24517v2, Section 5 (introductory discussion), p. 19: 'in the setting of conditionally independent information structures with a fixed and known {0,1} state space, knowing the marginal prediction distribution will also make the problem trivial' (via Eqn. (1), p. 9)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_known_marginal_01_zero (lam u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - lam) / (x₁ * x₂ * (1 - lam) + (1 - x₁) * (1 - x₂) * lam))
      0 1 lam u₁ v₁ u₂ v₂ = 0 := by sorry
end PriorAgnosticAgg
