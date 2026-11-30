-- Prove2me | Theorems.hex_e6.hex_47.Thm_SennottDP_BOR_acoe_at_finite_passage
-- name    : SennottDP.BOR.acoe_at_finite_passage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:38:58.074834+00:00
-- url     : https://prove2.me/theorems/e64708ab-7b0a-47a7-81a2-bdbcb6161aea
-- title:
--   Theorem 7.4.3(i) for a finite set: equality in the ACOI
-- statement:
--   This is Theorem 7.4.3(i) of Sennott (1999), pp. 141–142, for a finite set.
--
--   Assume (SEN2) holds for $z$ with the function $M$, let $J\ge0$ satisfy $J=\lim_{\alpha\to1^-}(1-\alpha)V_\alpha(i)$ for every $i$, let $h$ be a limit function with $h\ge-L$ ($L\ge0$), and let $e$ be a stationary policy satisfying the ACOI
--   $$J+h(k)\ \ge\ C(k,e)+\sum_jP_{kj}(e)h(j),\qquad k\in S.$$
--   If $G$ is a finite set and $e\in\Re(i,G)$, then the inequality is an equality at $i$:
--   $$J+h(i)=C(i,e)+\sum_jP_{ij}(e)h(j),$$
--   i.e. the discrepancy $\Phi(i)$ of (7.28) vanishes. When $e$ realizes the minimum in the ACOI, this is the ACOE at the state $i$.
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Theorem 7.4.3(i), pp. 141-142

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- Sennott (1999), Theorem 7.4.3(i), pp. 141–142, for a finite set: assume (SEN2) for `z` with
`Mf`, `J = lim_{α→1⁻} (1−α)V_α(i)`, `h` a limit function with `h ≥ -L`, and `e` a stationary
policy satisfying the ACOI `J + h(k) ≥ C(k,e) + ∑_j P_{kj}(e) h(j)` at every state. If `G` is a
finite set with `e ∈ ℜ(i,G)`, then the ACOI is an equality at `i`:
`J + h(i) = C(i,e) + ∑_j P_{ij}(e) h(j)`. -/
theorem acoe_at_finite_passage {S Act : Type} [Countable S]
    (M : SennottDP.Discounted.MDC S Act) (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (L : ℝ)
    (hL : 0 ≤ L) (J : ℝ) (hJ0 : 0 ≤ J)
    (hJ : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)))
    (h : S → ℝ) (hh : IsLimitFunction M z h) (hhL : ∀ j, -L ≤ h j) (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (i : S) (G : Set S) (hG : G.Finite) (hR : InR e.toPolicy i G) :
    ((J + h i : ℝ) : EReal) = (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) := by sorry

end SennottDP.BOR
