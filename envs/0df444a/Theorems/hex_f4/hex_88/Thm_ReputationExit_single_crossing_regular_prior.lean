-- Prove2me | Theorems.hex_f4.hex_88.Thm_ReputationExit_single_crossing_regular_prior
-- name    : ReputationExit.single_crossing_regular_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:04:11.079281+00:00
-- url     : https://prove2.me/theorems/f4882fa8-1c03-5be5-b32a-0d295ff0b560
-- title:
--   Single crossing of the cutoff gain for a regular prior
-- statement:
--   This is a version of the uniqueness claim in the proof of Proposition 5 (Appendix, p. 36: "$\Phi(c',\cdot)$ is positive below the lower dominance region and has a unique zero"), under an explicit regularity condition on the prior. It is the single-crossing property that Theorem 2 needs at the commitment posture.
--
--   Consider the regime-change game with prior density $p$ and noise density $q$, both continuous, strictly positive, bounded and integrable, with $\int q = 1$. Fix a cost $c > 0$ and let $\theta_c = \frac{1}{1+c}$. Write $\Phi_\varsigma(c,y)$ for the interim gain from attacking at signal $y$ when all dissidents attack exactly at signals below $y$. Assume that the log-prior is
--
--   1. globally Lipschitz: for some $L$, $|\log p(s) - \log p(t)| \le L|s-t|$ for all $s,t$;
--   2. strictly differentiable at the risk-dominant threshold $\theta_c$, with derivative $b$.
--
--   Condition 2 holds, for instance, when $p$ is $C^1$ near $\theta_c$. Then there is $\varsigma_0 > 0$ such that for every $\varsigma \in (0,\varsigma_0)$ at which Assumption 3 holds, $\Phi_\varsigma(c,\cdot)$ crosses zero exactly once: there is $x^*$ with
--   $$\Phi_\varsigma(c,y) > 0 \ \text{ for } y < x^*, \qquad \Phi_\varsigma(c,y) < 0 \ \text{ for } y > x^*.$$
--
--   Assumption 3 by itself only makes the prior differentiable. The two conditions above control how the posterior moves with the signal near $\theta_c$, and that control is what makes the equilibrium cutoff unique for small noise. Together with the iterated-dominance results, this gives the uniqueness of the dissidents' equilibrium at $c$ assumed in Theorem 2.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Proposition 5, p. 36 ("Phi(c',.) is positive below the lower dominance region and has a unique zero"); repaired version with an explicit regularity hypothesis on log p

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem single_crossing_regular_prior (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {b L : ℝ}
    (hLip : ∀ s t, |Real.log (G.p s) - Real.log (G.p t)| ≤ L * |s - t|)
    (hstr : HasStrictDerivAt (fun θ => Real.log (G.p θ)) b (1 / (1 + c))) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by sorry
