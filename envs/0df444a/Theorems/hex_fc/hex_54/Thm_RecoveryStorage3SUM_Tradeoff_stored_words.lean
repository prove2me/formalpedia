-- Prove2me | Theorems.hex_fc.hex_54.Thm_RecoveryStorage3SUM_Tradeoff_stored_words
-- name    : RecoveryStorage3SUM.Tradeoff.stored_words
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:09:49.480629+00:00
-- url     : https://prove2.me/theorems/fc542964-e1ad-5cb0-a499-692fc4e96493
-- title:
--   Section 5.1: $A,B,R$, primes and partitions take $\le(3+J+JK)n$ words
-- statement:
--   Space of the stored sets, primes and partitions, from Section 5.1, p.13: 'The sets $A$, $B$ and $R$, and for each run its prime and its $K$ partitions, take $\tilde O(n)$ space in total.'
--
--   Let $n\ge1$ and let $a=|A|$, $b=|B|$, $r=|R|$ satisfy $a,b,r\le n$. Let $J$ be the number of runs and $K$ the number of partitions per run. Storing $A$, $B$, $R$, and for each run its prime (one word) and its $K$ partitions of $A$ (one part label per element of $A$) takes $a+b+r+J(1+Ka)$ words, and
--
--   $$a+b+r+J(1+Ka)\le(3+J+JK)\,n .$$
--
--   With $J=\Theta(\log n)$ runs and $K=\Theta(\log n)$ partitions per run, this is $O(n\log^2n)=\tilde O(n)$. The remaining space is that of the $JKL$ FN structures, which dominates.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('Space complexity. The sets A, B and R, and for each run its prime and its K partitions, take O~(n) space in total'), p.13; J = Theta(log n), K = Theta(log n), Section 3 and Figure 2, pp.6-8

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.13 ("The sets `A`, `B` and `R`, and for each run its prime and its `K`
partitions, take `Õ(n)` space in total"): with `|A|, |B|, |R| ≤ n`, storing `A`, `B`, `R` and,
for each of `J` runs, one prime and `K` partitions of `A` (each a labelling of the `|A|`
elements) takes `|A| + |B| + |R| + J (1 + K |A|) ≤ (3 + J + J K) n` words. -/
theorem stored_words (n a b r J K : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hr : r ≤ n) (hn : 1 ≤ n) :
    a + b + r + J * (1 + K * a) ≤ (3 + J + J * K) * n := by sorry

end RecoveryStorage3SUM.Tradeoff
