-- Prove2me | Theorems.hex_fb.hex_32.Thm_ReputationExit_dominance_regions
-- name    : ReputationExit.dominance_regions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:00:36.325023+00:00
-- url     : https://prove2.me/theorems/fb32b5ca-2184-52dd-8f15-82be8a50ecc4
-- title:
--   Dominance regions $(-\infty,0)$ and $[1,\infty)$ and the induced bounds on the gain
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3, and let $\pi:\mathbb R\to[0,1]$ be any measurable attack profile with aggregate attack $A_\pi(\theta)=\int\pi(\theta+\varsigma e)q(e)\,de\in[0,1]$. Then the game has the dominance regions $(-\infty,0)$ and $[1,\infty)$:
--
--   1. if $\theta<0$ the regime falls whatever the dissidents do: $\theta<A_\pi(\theta)$;
--   2. if $\theta\ge1$ the regime survives whatever the dissidents do: $A_\pi(\theta)\le\theta$.
--
--   Consequently, for every cost of failure $c\ge-1$ and every signal $x$, the interim gain from attacking is sandwiched between the posterior probabilities of the two dominance regions:
--
--   $$
--   (1+c)\,F_\theta(0\mid x)-c\ \le\ U(c,\pi,x)\ \le\ (1+c)\,F_\theta(1\mid x)-c .
--   $$
--
--   Here $F_\theta(\cdot\mid x)$ is the posterior CDF of the strength given the signal $x$.
--
--   The proof of Proposition 5 (p. 35 of the source) invokes these dominance regions $[-\infty,0)$ and $(1,\infty]$ to apply the uniqueness argument of Frankel, Morris and Pauzner (2003). The gain bounds are the first round of iterated deletion of dominated strategies: attacking is dominant at signals where $F_\theta(0\mid x)>\frac{c}{1+c}$, and abstaining is dominant where $F_\theta(1\mid x)<\frac{c}{1+c}$.
--
--   **Formalization Note** The upper region is closed ($\theta\ge1$), since $A_\pi\le1$ and the regime survives when $A\le\theta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 ("the induced stage game is a finite monotone (decreasing) supermodular game with dominance regions [−∞, 0) and (1,∞]")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter

theorem dominance_regions (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (π : AttackProfile) :
    (∀ θ < 0, θ < G.attackMass ς π.1 θ) ∧ (∀ θ, 1 ≤ θ → G.attackMass ς π.1 θ ≤ θ) ∧
    ∀ c : ℝ, -1 ≤ c → ∀ x : ℝ,
      (1 + c) * G.condCdfTheta ς x 0 - c ≤ G.gain ς c π.1 x ∧
      G.gain ς c π.1 x ≤ (1 + c) * G.condCdfTheta ς x 1 - c := by sorry
