-- Prove2me | Theorems.hex_e3.hex_43.Thm_ReputationExit_static_zero_cost
-- name    : ReputationExit.static_zero_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:20:34.375699+00:00
-- url     : https://prove2.me/theorems/e343dbb4-1f4b-596e-918e-6e573050db5f
-- title:
--   Zero-cost static game: full attack and $P_\theta(0)\le \mathrm{var}(\theta)/\eta^2$
-- statement:
--   This is the zero-cost step of the proof of Theorem 2: in the static game where the long-run player is committed to the cost $c = 0$, the dissidents attack at every signal and the regime survives only when its strength reaches $1$.
--
--   Fix a noise level $\varsigma > 0$ at which Assumption 3 (informational regularity) holds, a set $C$ of long-run actions containing $0$, and an attack profile $\pi : \mathbb R \to [0,1]$ that is a Nash equilibrium of the dissidents' game against the pure action $\gamma = \delta_0$. Write $A(\theta) = \int \pi(\theta + \varsigma e)\, q(e)\, de$ for the aggregate attack, $P_\theta(\pi) = \int_{\{A(\theta) \le \theta\}} p(\theta)\, d\theta$ for the survival probability, and $\operatorname{var}(\theta) = \int (\theta-\mu)^2 p(\theta)\, d\theta$, assumed finite. Then:
--
--   1. $\pi(x) = 1$ for every signal $x$;
--   2. $A(\theta) = 1$ for every state $\theta$;
--   3. the survival probability equals the prior mass of $[1,\infty)$:
--   $$P_\theta(\pi) = \int_{1}^{\infty} p(\theta)\, d\theta;$$
--   4. for every $0 < \eta < 1 - \mu$,
--   $$P_\theta(\pi) \le \frac{\operatorname{var}(\theta)}{\eta^2}.$$
--
--   At zero cost a failed attack costs nothing, while an attack succeeds with positive posterior probability at every signal (every state below $0$ is in the lower dominance region). Attacking is therefore strictly optimal everywhere. As $\operatorname{var}(\theta) \to 0$ this bound gives $P_\theta(0) \to 0$, the second half of the Chebyshev comparison used to prove Theorem 2.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 2, p. 36: "similarly P_theta(0) -> 0 as tau -> 0"; uses Assumption 3 and the Chebyshev step

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem static_zero_cost (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π : AttackProfile) (hπ : π ∈ G.nash ς (PMF.pure ⟨0, h0⟩))
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1 - G.mu) :
    (∀ x, π.1 x = 1) ∧ (∀ θ, G.attackMass ς π.1 θ = 1) ∧
    G.survivalProb ς π.1 = ∫ θ in Ici 1, G.p θ ∧
    G.survivalProb ς π.1 ≤ G.variance / η ^ 2 := by sorry
