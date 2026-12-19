-- Prove2me | Theorems.hex_ed.hex_f8.Thm_ReputationExit_ic_small_variance
-- name    : ReputationExit.ic_small_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:33:15.735703+00:00
-- url     : https://prove2.me/theorems/edf83092-f277-5095-aec2-dfbd4b12a912
-- title:
--   Incentive constraint holds for small prior variance
-- statement:
--   This is the step of the proof of Theorem 2 that closes the forward direction: when the prior variance is small, the long-run player's incentive constraint for the commitment posture holds.
--
--   Fix a noise level $\varsigma > 0$ at which Assumption 3 holds, and a set $C$ of long-run actions containing $0$. Let $\pi_0$ be a Nash profile of the dissidents against the pure action $0$. Let $\pi$ be any attack profile under which the regime survives every state $\theta \ge \mu - \eta$, that is, $A_\pi(\theta) \le \theta$ whenever $\theta \ge \mu - \eta$, where $0 < \eta < 1 - \mu$. Assume $\operatorname{var}(\theta) = \int(\theta-\mu)^2 p(\theta)\,d\theta$ is finite. Write $f = P_\theta(\pi)$ and $f_0 = P_\theta(\pi_0)$ for the survival probabilities. If $\kappa < 1$ and
--   $$\frac{\operatorname{var}(\theta)}{\eta^2}\,(2-\kappa) < 1-\kappa,$$
--   then the incentive constraint holds strictly:
--   $$\kappa\,(1-f_0) < f - f_0 .$$
--
--   In the forward direction of Theorem 2, $\pi$ is the equilibrium against $c^*$, whose critical state $\theta^*(c^*)$ lies below $\mu - \eta$, and $\kappa = \kappa(c^*) < 1$. As $\tau \to 0$ the variance condition holds, and Theorem 1 then delivers the commitment payoff.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 2, p. 36: "Pθ(c*) ≥ 1 − var(θ)/η² ... similarly Pθ(0)→0 as τ→0; together this implies the incentive constraint holds"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem ic_small_variance (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π0 : AttackProfile) (hπ0 : π0 ∈ G.nash ς (PMF.pure ⟨0, h0⟩))
    (π : AttackProfile) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1 - G.mu)
    (hπ : ∀ θ, G.mu - η ≤ θ → G.attackMass ς π.1 θ ≤ θ) {k : ℝ} (hk : k < 1)
    (hsmall : G.variance / η ^ 2 * (2 - k) < 1 - k) :
    k * (1 - G.survivalProb ς π0.1) < G.survivalProb ς π.1 - G.survivalProb ς π0.1 := by sorry
