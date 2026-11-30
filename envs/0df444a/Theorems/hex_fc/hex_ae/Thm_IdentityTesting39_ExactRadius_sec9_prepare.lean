-- Prove2me | Theorems.hex_fc.hex_ae.Thm_IdentityTesting39_ExactRadius_sec9_prepare
-- name    : IdentityTesting39.ExactRadius.sec9_prepare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:59.228804+00:00
-- url     : https://prove2.me/theorems/fcae74c0-b928-5cc9-82f5-e0c6fa1b1708
-- title:
--   Preparation of scalar laws with total deficit exactly $\varepsilon$ (§9)
-- statement:
--   Throughout, $q$ is a reference vector on a finite label set $\iota$, and a prepared two-point family $(\ell_i,u_i,\pi_i)$ describes independent scalar laws $U_i$ with $\mathbb P(U_i=\ell_i)=\pi_i$, $\mathbb P(U_i=u_i)=1-\pi_i$, mean $r_i=\pi_i\ell_i+(1-\pi_i)u_i$ and expected squared displacement $w_i=\mathbb E(U_i-q_i)^2$ (see the definition `IdentityTesting39_ExactRadius_Sec9Prior`). The costs are $T_q(r)=(r-q)^2/(r+q)$ and $\Phi_q(w)=w^2/(q^2+w)$.
--
--   Let $q$ be a probability vector and $\varepsilon>0$, and let $(r_i,w_i,e_i,d_i)_{i\in\iota}$ be a feasible all-coordinate moment family: each tuple consists of the scalar moments of a law on $[0,1]$, $\sum_i r_i=1$ and $\sum_i d_i\ge\varepsilon$. Then there is a prepared two-point family $(\ell_i,u_i,\pi_i)$ with total deficit exactly $\varepsilon$, means $r'_i\le q_i$, lower probabilities $\pi_i\ge 1/2$ and the local amplitude bound, such that both costs do not increase:
--
--   $$\sum_i T_{q_i}(r'_i)\le\sum_i T_{q_i}(r_i),\qquad \sum_i\Phi_{q_i}(w'_i)\le\sum_i\Phi_{q_i}(w_i).$$
--
--   This is the preparation step of §9: mix each law with the point mass at $q_i$ so that the total deficit is exactly $\varepsilon$, replace it by the minimum-variance (local or sparse) law of (8), and project means above $q_i$ down to $q_i$ while preserving deficits. The resulting laws are nonnegative (possibly exceeding one) and are used as Poisson intensities.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9 first paragraph (printed p.12, PDF p.13), referring to the preparation in §7 (printed p.10) and the minimum-variance laws of §5 display (8) (printed p.6)

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9, first paragraph (printed p.12 / PDF p.13), with the preparation of §7 (printed p.10):
mix to total deficit exactly ε, take minimum-variance laws (8), project means down to q_i. -/
theorem sec9_prepare {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ)
    (x : MomentFamily ι) (hq : ProbabilityVector q) (hε : 0 < ε)
    (hx : x ∈ feasibleMoments q ε .all) :
    ∃ ℓ u π : ι → ℝ, PreparedLaws q ε ℓ u π ∧
      (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ meanCost q x ∧
      (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ quadraticCost q .all x := by
  sorry

end IdentityTesting39.ExactRadius
