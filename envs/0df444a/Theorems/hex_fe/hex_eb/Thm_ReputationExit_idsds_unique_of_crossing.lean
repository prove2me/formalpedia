-- Prove2me | Theorems.hex_fe.hex_eb.Thm_ReputationExit_idsds_unique_of_crossing
-- name    : ReputationExit.idsds_unique_of_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:11:51.20516+00:00
-- url     : https://prove2.me/theorems/feeba6af-8752-5af4-96ba-368e73130c78
-- title:
--   Proposition 5(1) from dominance regions and single crossing of $\Phi(c,\cdot)$
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3, with a cost of failure $c>0$. Write $F_\theta(\cdot\mid x)$ for the posterior CDF of the strength and
--
--   $$
--   \Phi(c,y)=U\bigl(c,\mathbf 1\{\cdot<y\},y\bigr)
--   $$
--
--   for the gain from attacking at the cutoff signal $y$ when everybody uses the cutoff $y$. Suppose:
--
--   1. there is a lower dominance region in signals: $F_\theta(0\mid x)>\frac{c}{1+c}$ for all $x<\ell_0$;
--   2. there is an upper dominance region in signals: $F_\theta(1\mid x)<\frac{c}{1+c}$ for all $x\ge u_0$;
--   3. $\Phi(c,\cdot)$ crosses zero once, at $x^*$: $\Phi(c,y)>0$ for $y<x^*$ and $\Phi(c,y)<0$ for $y>x^*$.
--
--   Then the conclusion of Proposition 5(1) holds at this cost:
--
--   - the indifference condition $\Phi(c,x^*)=U_i(c,x^*,x^*)=0$ holds;
--   - the cutoff strategy $s(x)=\mathbf 1\{x<x^*\}$ survives iterated deletion of strictly dominated strategies;
--   - every strategy surviving IDSDS coincides with $s$ almost surely with respect to the law of a dissident's signal.
--
--   This packages the global-games argument used for Proposition 5 (p. 35 of the source). The cutoff $x^*$ is an equilibrium because the gain against it is nonincreasing in the signal and vanishes at $x^*$. Every other survivor is sandwiched by the iterated-dominance argument and can differ from $s$ only at the single signal $x^*$, which has probability zero.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5(1), pp. 20-21, and its proof, p. 35 (U_i(c,x*(c),x*(c)) = 0; uniqueness via Frankel, Morris and Pauzner 2003)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem idsds_unique_of_crossing (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {c : ℝ} (hc : 0 < c) (xs ℓ0 u0 : ℝ)
    (hdomL : ∀ x < ℓ0, c / (1 + c) < G.condCdfTheta ς x 0)
    (hdomU : ∀ x, u0 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c))
    (hpos : ∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y)
    (hneg : ∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) :
    G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 ∧
    G.SurvivesIDSDS ς c (RegimeGame.cutoff xs) ∧
    ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1 := by sorry
