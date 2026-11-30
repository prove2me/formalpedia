-- Prove2me | Theorems.hex_e2.hex_7f.Thm_SubsetSumPartialMatch_SubsetSum_att_cost_bound
-- name    : SubsetSumPartialMatch.SubsetSum.att_cost_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:03:31.084685+00:00
-- url     : https://prove2.me/theorems/e27f7f9c-11cd-4617-be71-e063a35b8c0e
-- title:
--   Cost budget of one attempt: $2^{(1/2-\xi/9+2\varepsilon/3)n}$ up to $(n+1)^2$
-- statement:
--   Let $l,r\ge0$, $\xi>0$ and $\varepsilon>0$ be reals with $l+r\le\tfrac12-2\xi$. There is a constant $C>0$ with the following property. Let $z\in\mathbb Z^n$ with $n>0$, let $m=6\lceil n/6\rceil$ and $z'$ the zero-padding of $z$ to length $m$, and assume the many-sums case
--
--   $$N_{\mathrm{sum}}(z')>2^{(1-2\xi/3)m/3}.$$
--
--   Then for every layer $w\le m/6$, with $s=3w/m$, split point $\ell=\ell(m,w)$, $t=\lfloor\log_2 N_{\mathrm{sum}}(z')\rfloor$, caps $\mathrm{cap}_L=\lfloor16m^2 2^{m/3+\ell}/2^t\rfloor$, $\mathrm{cap}_R=\lfloor16m^2\binom{m/3}{w}2^w2^{m-m/3-\ell}/2^t\rfloor$ and half-lists $A_1,A_2,B_1,B_2$ of Lemma 2.7,
--
--   $$2^{m/3}+|A_1|+|A_2|+|B_1|+|B_2|+\mathrm{cap}_L+\mathrm{cap}_R+2^{(l+\varepsilon)n_s}\mathrm{cap}_L+2^{(r+\varepsilon)n_s}\mathrm{cap}_R\ \le\ C\,(n+1)^2\,2^{(1/2-\xi/9+2\varepsilon/3)n},$$
--
--   where $n_s=(2-2s)m/3$ is the padded partial-match length.
--
--   This is the deterministic budget of one capped attempt of Theorem 2.2: the caps exceed the expected numbers of surviving records only by the factor $8m^2$, and Lemma 2.4 together with $2^t>N_{\mathrm{sum}}/2$ gives the exponent $1/2+(1-\xi)/3-(1-2\xi/3)/3+2\varepsilon/3=1/2-\xi/9+2\varepsilon/3$.
--
--   **Formalization Note** The left-hand side is stated with `leftHalf1/2`, `rightHalf1/2`, `capLeft`, `capRight` (definition file `AttIface`) and `pmCost`.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, 'Putting things together', p. 14 (expected time 2^{o(n)}(2^{5n/12}+2^{(1/2−ξ/6)n}+2^{n/2+(1−ξ)n/3+2εn/3}/N_sum)), with Lemma 2.4 (p. 12) and the many-sums case N_sum > 2^{(1−2ξ/3)n/3} (p. 11).

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
namespace SubsetSumPartialMatch.SubsetSum

/-- Cost budget of one attempt in the many-sums case (proof of Theorem 2.2, pp. 13–14, and
Lemma 2.7). Let `l, r ≥ 0`, `ξ > 0`, `l + r ≤ 1/2 - 2ξ`, `ε > 0`. For an instance `z` of length
`n > 0` with many prefix sums (`ManySums ξ z`) and padded length `m = padLen n`, every layer
`w ≤ m/6` with split point `ℓ = splitPoint m l r (3w/m)` satisfies: the sum of `2^{m/3}`, the four
half-list sizes of Lemma 2.7, the two scan caps, and the partial-match cost
`2^{(l+ε)n_s} cap_L + 2^{(r+ε)n_s} cap_R` (`n_s = (2-2s)m/3`) is at most
`C (n+1)² 2^{(1/2 - ξ/9 + 2ε/3) n}`, with `C` depending only on `l, r, ξ, ε`. -/
theorem att_cost_bound {l r ξ ε : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : Fin n → ℤ), 0 < n → ManySums ξ z → ∀ w ≤ padLen n / 6,
      (2 : ℝ) ^ (padLen n / 3) +
        ((leftHalf1 (padLen n) (splitPoint (padLen n) l r (density (padLen n) w))).card +
         (leftHalf2 (padLen n) (splitPoint (padLen n) l r (density (padLen n) w))).card +
         (rightHalf1 (padLen n) (splitPoint (padLen n) l r (density (padLen n) w)) w).card +
         (rightHalf2 (padLen n) (splitPoint (padLen n) l r (density (padLen n) w)) w).card +
         capLeft (padLen n) (splitPoint (padLen n) l r (density (padLen n) w)) (Nsum (padZ z)) +
         capRight (padLen n) (splitPoint (padLen n) l r (density (padLen n) w)) w
           (Nsum (padZ z)) : ℕ) +
        pmCost (padLen n) l r ε (density (padLen n) w)
          (capLeft (padLen n) (splitPoint (padLen n) l r (density (padLen n) w))
            (Nsum (padZ z)))
          (capRight (padLen n) (splitPoint (padLen n) l r (density (padLen n) w)) w
            (Nsum (padZ z))) ≤
        C * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 / 2 - ξ / 9 + 2 * ε / 3) * n) := by
  sorry

end SubsetSumPartialMatch.SubsetSum
