-- Prove2me | Theorems.hex_fe.hex_55.Thm_RecoveryStorage3SUM_Tradeoff_avoid_prob
-- name    : RecoveryStorage3SUM.Tradeoff.avoid_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:16:58.45398+00:00
-- url     : https://prove2.me/theorems/fe55217c-2d60-5bb4-9605-7c27e644036d
-- title:
--   Lemma 4.1: $\binom am/\binom nm\le(a/n)^m$ (random subset misses $w$ elements)
-- statement:
--   Sampling without replacement, first inequality in the proof of Lemma 4.1, Section 4.1, p.10.
--
--   Let $a\le n$ and $m$ be natural numbers. Then
--
--   $$\binom{a}{m}\,n^m\le a^m\binom{n}{m},\qquad\text{equivalently}\qquad \frac{\binom am}{\binom nm}\le\Bigl(1-\frac{n-a}{n}\Bigr)^m.$$
--
--   Here $\binom am/\binom nm$ is the probability that a uniformly random $m$-subset $R$ of an $n$-element set $A$ avoids a fixed set of $w=n-a$ elements. In Lemma 4.1 those are the $\mathrm{count}(c)$ elements $a\in A$ with $c-a\in B$, and $R$ has size $|R|=m$. The inequality is the bound
--
--   $$\Pr[R\text{ misses all of them}]\le\bigl(1-\mathrm{count}(c)/n\bigr)^{|R|},$$
--
--   which the proof then bounds by $e^{-|R|\,\mathrm{count}(c)/n}$.
--
--   **Formalization Note** The statement is cleared of denominators so that it holds in $\mathbb N$ for all $a\le n$, including $n=0$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 (first inequality, (1-count(c)/n)^{|R|}), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.1, p.10: a uniformly random `m`-subset `R` of the `n`-set `A` avoids a fixed
set of `w = n - a` elements with probability `C(a, m) / C(n, m) ≤ (a / n)^m = (1 - w/n)^m`;
cleared of denominators, `C(a, m) · n^m ≤ a^m · C(n, m)` for `a ≤ n`. -/
theorem avoid_prob (n a : ℕ) (ha : a ≤ n) (m : ℕ) :
    Nat.choose a m * n ^ m ≤ a ^ m * Nat.choose n m := by sorry

end RecoveryStorage3SUM.Tradeoff
