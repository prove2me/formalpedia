-- Prove2me | Theorems.hex_df.hex_32.Thm_Helfgott_prop_12_2_4_book
-- name    : Helfgott.prop_12_2_4_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:56:27.402615+00:00
-- url     : https://prove2.me/theorems/df327bbe-2496-599b-b990-56b3cc4203fd
-- title:
--   Major-arc l2 mass bound, weight quotient (book)
-- statement:
--   Proposition 12.2.4 of Helfgott (book normalisation): the quotient bound for the large-sieve weight.
--   Let $Q_0, Q \geq 1$ with $20000\,Q_0 \leq Q$, $Q_0 \geq 10^5$ and $\log Q_0 \leq 0.6\log Q$. For every
--   $q \geq 1$ with $q \leq Q_0$ and every $s \geq 1$ with $s \leq Q_0/q$,
--   \[ \frac{G_q(Q_0/(sq))}{G_q(Q/(sq))} \leq \frac{\log Q_0 + 2}{\log Q + c_E}, \]
--   where $G_q(R) = \sum_{r \leq R, (r,q)=1} \mu^2(r)/\varphi(r)$ is the weight of [H, (12.2)] and
--   $c_E = 1.33258$ a downward rounding of $\gamma + \sum_p \log p/(p(p-1))$.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LSQuot6.lean:69 prop_12_2_4

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem prop_12_2_4_book {Q Q₀ : ℝ} (hQ : 20000 * Q₀ ≤ Q) (hQ₀ : 1e5 ≤ Q₀)
    (hρ : Real.log Q₀ ≤ 0.6 * Real.log Q) {q : ℕ} (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q₀) {s : ℝ}
    (hs : 1 ≤ s) (hsQ : s ≤ Q₀ / q) :
    Gq q (Q₀ / (s * q)) ≤ (Real.log Q₀ + 2) / (Real.log Q + cE) * Gq q (Q / (s * q)) := by sorry

end Helfgott
