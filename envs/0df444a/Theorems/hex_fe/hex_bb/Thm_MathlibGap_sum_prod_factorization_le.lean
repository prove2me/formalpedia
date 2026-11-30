-- Prove2me | Theorems.hex_fe.hex_bb.Thm_MathlibGap_sum_prod_factorization_le
-- name    : MathlibGap.sum_prod_factorization_le
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:35:49.694937+00:00
-- url     : https://prove2.me/theorems/febbab57-8e02-4ea1-b3b2-b315d7075546
-- title:
--   Finite Euler-product bound for sums of multiplicative weights
-- statement:
--   Let $N\ge0$ and let $H(p,k)\ge0$ be real numbers indexed by naturals $p,k$ with $H(p,0)=1$ for every $p$. Then
--   $$\sum_{q=1}^{N}\ \prod_{p\mid q}H\big(p,v_p(q)\big)\le\prod_{\substack{p\le N\\ p\text{ prime}}}\ \sum_{k=0}^{N}H(p,k),$$
--   where $v_p(q)$ is the exponent of $p$ in $q$. Expanding the right side gives every product $\prod_pH(p,k_p)$ with $k_p\le N$; distinct $q\le N$ give distinct exponent vectors, and the other terms are nonnegative. Applied to $H(p,k)=f(p^k)$ it bounds $\sum_{q\le N}f(q)$ for a nonnegative multiplicative $f$ by a finite Euler product.
-- source:
--   Standard Euler-product argument, as used in Rankin's trick. Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

namespace MathlibGap

theorem sum_prod_factorization_le (N : ℕ) (H : ℕ → ℕ → ℝ) (h0 : ∀ p, H p 0 = 1)
    (hnn : ∀ p k, 0 ≤ H p k) :
    ∑ q ∈ Finset.Icc 1 N, ∏ p ∈ q.primeFactors, H p (q.factorization p) ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), H p k := by sorry

end MathlibGap
