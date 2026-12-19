-- Prove2me | Theorems.hex_e2.hex_b0.Thm_ReputationExit_single_crossing_lipschitz_prior
-- name    : ReputationExit.single_crossing_lipschitz_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:22:10.291756+00:00
-- url     : https://prove2.me/theorems/e2b0cc00-8928-50b9-9629-9b8047d73a5e
-- title:
--   Single crossing at small noise for Lipschitz, log-smooth priors
-- statement:
--   This is a single-crossing (uniqueness) result for the dissidents' regime-change game at small noise, stated under a regularity condition on the prior that holds for Gaussian priors.
--
--   Let $q$ be a continuous, strictly positive, bounded noise density with $\int q = 1$, and let $p$ be a continuous, strictly positive, bounded, integrable prior density. Fix a cost $c > 0$ of a failed attack and write $\theta_c = \tfrac{1}{1+c}$. Assume:
--
--   1. $p$ is Lipschitz: $|p(s) - p(t)| \le L_p\,|s - t|$ for all $s, t$;
--   2. $\log p$ is strictly differentiable at $\theta_c$ with derivative $b$, i.e.
--   $$\log p(s) - \log p(t) - b\,(s - t) = o(|s - t|) \quad \text{as } s, t \to \theta_c .$$
--
--   Then there is $\varsigma_0 > 0$ such that for every noise level $\varsigma \in (0, \varsigma_0)$ at which Assumption 3 holds, the gain from attacking at one's own cutoff, $\Phi(y) = U(c, y, y)$ (the interim gain at signal $y$ when everyone uses the cutoff strategy $\mathbf 1\{x < y\}$), crosses zero exactly once: there is $x^*$ with
--   $$\Phi(y) > 0 \text{ for } y < x^*, \qquad \Phi(y) < 0 \text{ for } y > x^* .$$
--
--   The paper invokes this uniqueness in the proof of Proposition 5 and in Theorem 2 ("for all $\varsigma$ sufficiently small, $s(x,c) = \mathbf 1\{x < x^*(c)\}$ is the unique equilibrium"). An earlier platform version required $\log p$ to be globally Lipschitz, which excludes Gaussian priors. Here that is weakened to Lipschitz continuity of $p$ itself, together with local regularity at $\theta_c$. Every $C^1$ density with bounded derivative and positive value at $\theta_c$ qualifies, Gaussians included.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Proposition 5, p. 35 ('for all ς sufficiently small, s(x,c)=1{x<x*(c)} is the unique equilibrium strategy profile') and proof of Theorem 2, p. 36

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem single_crossing_lipschitz_prior (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {b Lp : ℝ}
    (hpL : ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hstr : HasStrictDerivAt (fun θ => Real.log (G.p θ)) b (1 / (1 + c))) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by sorry
