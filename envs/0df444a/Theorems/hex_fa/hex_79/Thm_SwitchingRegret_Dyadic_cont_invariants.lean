-- Prove2me | Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
-- name    : SwitchingRegret.Dyadic.cont_invariants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:22.104911+00:00
-- url     : https://prove2.me/theorems/fa791858-3779-43f6-8c83-5acd3af67bee
-- title:
--   Invariants of the fixed-rate continuation of Algorithm 1
-- statement:
--   Let $2\le K<T$, let $\ell\in[0,1]^{T\times K}$, let $j,\tau\in\{1,\ldots,T\}$ and let $\xi$ be any epoch seed. Consider the fixed-rate continuation of epoch $j$ started at round $\tau$ (main rate $\eta_j$, no restarts), and the decision made at a round $t\in\{\tau,\ldots,T\}$, with state $(q_t,A_t,(x_{t,J}),(\eta_J),C)$ after the interval launches of round $t$ and sampling distribution $p_t$. Then:
--
--   1. the epoch label is $j$ and the routing bit is the threshold of the routing seed of round $t$;
--   2. $q_t$ is a probability vector with $q_{t,i}\ge 1/(KT)$ for all $i$;
--   3. $p_t$ is a probability vector and $q_{t,i}\le 2p_{t,i}$ for all $i$;
--   4. $J\in A_t$ iff $J$ is a canonical dyadic interval with $\tau\le\min J\le t\le\max J$;
--   5. every active $J$ carries the rate $\eta_J=\alpha\eta_j/U_J$;
--   6. all interval iterates $x_{t,J}$ have positive coordinates and total mass $<1$;
--   7. $\alpha|A_t|\le 1/2$;
--   8. on a challenge round, $\alpha\sum_{J\in A_t}\bigl((1-\|x_{t,J}\|_1)q_{t,i}+x_{t,J,i}\bigr)\le p_{t,i}$ for every arm $i$;
--   9. the credit carried into round $t$ is the continuation credit $C^{\rm cont}_{j,t-1}=\sum_{s=\tau}^{t-1}Z_s$;
--   10. the credit sample satisfies $|Z_t|\le1$.
--
--   These are the deterministic facts about the algorithm used by every lemma of Section 4 and Appendix A.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Algorithm 1 (PDF p.5), Section 4 (PDF p.10: $|A_t|\le L$, $p_t\ge q_t/2$, $|Z_t|\le1$) and Appendix A.7.2 (PDF p.25)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem cont_invariants {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (t : ℕ) (ht : t ∈ Finset.Icc tau T) :
    let c := cont ell j tau xi t
    c.state.epoch = j ∧ c.main = mainRound xi t ∧
      simplex c.state.q ∧ (∀ i, 1 / ((K : ℝ) * T) ≤ c.state.q i) ∧
      simplex c.p ∧ (∀ i, c.state.q i ≤ 2 * c.p i) ∧
      (∀ J, J ∈ c.state.active ↔ (J ∈ future T tau ∧ first J ≤ t ∧ t ≤ last J)) ∧
      (∀ J ∈ c.state.active, c.state.rates J = intervalRate K T j xi J) ∧
      (∀ J i, 0 < c.state.x J i) ∧ (∀ J, mass (c.state.x J) < 1) ∧
      alpha T * (c.state.active.card : ℝ) ≤ 1 / 2 ∧
      (c.main = false → ∀ i, alpha T * ∑ J ∈ c.state.active,
          ((1 - mass (c.state.x J)) * c.state.q i + c.state.x J i) ≤ c.p i) ∧
      c.state.credit = continuationCredit ell j tau xi (t - 1) ∧
      |creditSample c (ell t c.arm)| ≤ 1 := by sorry

end SwitchingRegret.Dyadic
