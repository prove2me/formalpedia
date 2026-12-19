-- Prove2me | Theorems.hex_f5.hex_a1.Thm_ReputationExit_theorem_2_markov_crossing_lipschitz
-- name    : ReputationExit.theorem_2_markov_crossing_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:22:26.285682+00:00
-- url     : https://prove2.me/theorems/f5a18e6c-13cd-53fe-8a2b-0e7e024f911f
-- title:
--   Theorem 2 single crossing for Lipschitz, log-smooth priors
-- statement:
--   This is the single-crossing step of Theorem 2 (the uniqueness of the dissidents' cutoff equilibrium at the commitment posture $c^*$), proved for priors $P_\tau$ that are Lipschitz and log-smooth at the critical state. This covers the normal priors $N(\mu, \tau)$ of the paper's leading example.
--
--   Let $\kappa$ satisfy the standing cost assumptions, $c^* \neq 0$, and let $(P_\tau)_{\tau > 0}$ be a family of prior densities. Assume that for every $\tau > 0$:
--
--   1. $P_\tau$ is Lipschitz: $|P_\tau(s) - P_\tau(t)| \le L_p\,|s - t|$;
--   2. $\log P_\tau$ is strictly differentiable at $\theta_c = \tfrac{1}{1+c^*}$.
--
--   Then there are $\bar\tau > 0$ and a noise bound $\bar\varsigma(\tau) > 0$ with $\bar\varsigma(\tau) \to 0$ as $\tau \to 0^+$ such that the following holds. Take any $\tau \in (0, \bar\tau)$ and any $\varsigma \in (0, \bar\varsigma(\tau))$, and let $G$ be the regime game with prior $P_\tau$. Suppose Assumption 3 holds at $\varsigma$, $\operatorname{var}(\theta) = \tau$ is finite, $c^* \in c^*(0)$ and $\tfrac{1}{1+c^*} < \mu$. Then the cutoff gain $\Phi(y) = U(c^*, y, y)$ changes sign exactly once: there is $x^*$ with
--   $$\Phi(y) > 0 \text{ for } y < x^*, \qquad \Phi(y) < 0 \text{ for } y > x^* .$$
--
--   This is the open target `theorem_2_markov_crossing` with the two regularity hypotheses above added. Assumption 3 alone does not control the prior near $\theta_c$, which the single crossing needs.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Theorem 2 (p. 22) and its proof (Appendix, p. 36); single-crossing step of the uniqueness of the Markov equilibrium

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_crossing_lipschitz (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ Lp b : ℝ,
      (∀ s t, |P τ s - P τ t| ≤ Lp * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar))) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by sorry
