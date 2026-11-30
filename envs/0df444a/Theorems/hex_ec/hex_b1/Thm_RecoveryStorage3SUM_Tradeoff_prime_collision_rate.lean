-- Prove2me | Theorems.hex_ec.hex_b1.Thm_RecoveryStorage3SUM_Tradeoff_prime_collision_rate
-- name    : RecoveryStorage3SUM.Tradeoff.prime_collision_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:03:06.499314+00:00
-- url     : https://prove2.me/theorems/ecb11523-2a64-4a4d-a297-53138ba385ac
-- title:
--   Lemma 2.2 at $R=n^{2-\delta}\log^3 n$: collisions w.p. $O(1/(n^{2-\delta}\log^2 n))$
-- statement:
--   Collision rate of the random prime, Section 3 (p.6) and fact (b) in the proof of Lemma 4.3 (p.11).
--
--   Each run draws a uniformly random prime $p\in[R,2R)$ with $R=n^{2-\delta}\log^3 n$. By Lemma 2.2, for fixed distinct $u,v$ we have $\Pr[u\equiv v\pmod p]=O(\log n/R)$. Let $n>1$. If $P\le\kappa\log n/(n^{2-\delta}\log^3 n)$, then
--
--   $$P\le\frac{\kappa}{n^{2-\delta}\log^2 n}.$$
--
--   That is, two distinct values collide modulo the run's prime with probability $O\bigl(1/(n^{2-\delta}\log^2 n)\bigr)$. This form of Lemma 2.2 is used in Lemmas 4.3, 4.4 and 4.6.
--
--   **Formalization Note** $\kappa$ is the implied constant of Lemma 2.2 and $\log$ is the natural logarithm.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 (prime range), p.6; Lemma 2.2, p.6; proof of Lemma 4.3 fact (b), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3 and Lemma 4.3 (b), pp.6, 11: with primes drawn from `[R, 2R)` for
`R = n^{2-δ} log³ n`, Lemma 2.2 gives collision probability `O(log n / R)`, which is
`O(1/(n^{2-δ} log² n))`: `κ log n / (n^{2-δ} log³ n) = κ / (n^{2-δ} log² n)`. -/
theorem prime_collision_rate (n δ κ P : ℝ) (hn : 1 < n)
    (hP : P ≤ κ * Real.log n / (n ^ (2 - δ) * Real.log n ^ 3)) :
    P ≤ κ / (n ^ (2 - δ) * Real.log n ^ 2) := by sorry

end RecoveryStorage3SUM.Tradeoff
