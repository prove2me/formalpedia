-- Prove2me | Theorems.hex_fe.hex_a4.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_dual
-- name    : RecoveryStorage3SUM.Tradeoff.miss_prob_dual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:13.362238+00:00
-- url     : https://prove2.me/theorems/fea4cf7e-f8f5-5e52-a091-3853cdd46686
-- title:
--   Lemma 4.1 duality: $\binom bm\binom a{a-b}=\binom am\binom{a-m}{a-b}$
-- statement:
--   Duality of the miss probability in Lemma 4.1 (p.10).
--
--   Let $m\le b\le a$ be natural numbers. Then
--
--   $$\binom bm\binom a{a-b}=\binom am\binom{a-m}{a-b},\qquad\text{equivalently}\qquad \frac{\binom bm}{\binom am}=\frac{\binom{a-m}{a-b}}{\binom a{a-b}}.$$
--
--   The left ratio is the probability that a uniformly random $m$-element sample of an $a$-element universe avoids a fixed set of $a-b$ witnesses; this is the event "$R$ misses every witness of $c$" in Lemma 4.1, with $a=n$, $m=|R|$ and $a-b=\mathrm{count}(c)$. The right ratio is the probability that a uniformly random set of $a-b$ elements avoids a fixed $m$-element set. The identity lets one analyze the miss event from either side: in particular, $(1-|R|/n)^{\mathrm{count}(c)}$ and $(1-\mathrm{count}(c)/n)^{|R|}$ bound the same probability.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (probability that R misses every witness of a heavy value), p.10; sample/witness duality of the hypergeometric miss probability

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Duality of the miss probability in Lemma 4.1 (p.10): for `m ≤ b ≤ a`,
`C(b, m) · C(a, a - b) = C(a, m) · C(a - m, a - b)`, i.e. the probability `C(b,m)/C(a,m)` that a
random `m`-sample avoids a fixed set of `a - b` witnesses equals the probability
`C(a-m, a-b)/C(a, a-b)` that a random `(a-b)`-set avoids a fixed `m`-sample. -/
theorem miss_prob_dual (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    b.choose m * a.choose (a - b) = a.choose m * (a - m).choose (a - b) := by sorry

end RecoveryStorage3SUM.Tradeoff
