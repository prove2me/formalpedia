-- Prove2me | Theorems.hex_fb.hex_10.Thm_ReputationExit_critical_state_deriv
-- name    : ReputationExit.critical_state_deriv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:39:26.900513+00:00
-- url     : https://prove2.me/theorems/fb10a4b8-29b5-5221-b09f-7c41511b6208
-- title:
--   The critical state is differentiable: $\hat\theta'(x)=q(u)/(q(u)+\varsigma)$
-- statement:
--   This is the implicit-function step in the proof of Proposition 5 (Appendix, p. 35). There, differentiating $F_x(x^*\mid\theta)-\theta$ shows that the critical state is globally $C^1$.
--
--   Signals are $x_i=\theta+\varsigma\varepsilon_i$ with noise level $\varsigma>0$. The noise has a continuous, strictly positive density $q$ with $\int q=1$ and distribution function $Q$. When all dissidents attack exactly at signals below $x$, the attack mass in state $\theta$ is $Q\big((x-\theta)/\varsigma\big)$. The regime falls exactly in the states $\theta\le\hat\theta(x)$.
--
--   Then for every cutoff $x$:
--
--   1. the critical state solves the fixed-point equation
--   $$\hat\theta(x)=Q\!\left(\frac{x-\hat\theta(x)}{\varsigma}\right);$$
--
--   2. $\hat\theta$ is differentiable at $x$, with
--   $$\hat\theta'(x)=\frac{q(u)}{q(u)+\varsigma},\qquad u=\frac{x-\hat\theta(x)}{\varsigma}.$$
--
--   In particular $0<\hat\theta'(x)<1$. Raising the cutoff increases the critical state, but by less than one for one. This is the smoothness of the critical state used in the first-order analysis of Proposition 5 and Theorem 2.
--
--   **Formalization Note** The critical-state map is quantified universally through its defining property $\theta\le A(\text{cutoff }k)(\theta)\iff\theta\le\hat\theta(k)$. The attack mass is `G.attackMass ς (RegimeGame.cutoff x).1`.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Proposition 5, p. 35 ("Differentiating yields d/dtheta(F_x(x*(c)|theta) - theta) = d/d2 F_x(x*(c)|theta) - 1 < 0 ... this then implies theta*(c) is globally C1")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem critical_state_deriv (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (x : ℝ) :
    θh x = G.attackMass ς (RegimeGame.cutoff x).1 (θh x) ∧
      HasDerivAt θh (G.q ((x - θh x) / ς) / (G.q ((x - θh x) / ς) + ς)) x := by sorry
