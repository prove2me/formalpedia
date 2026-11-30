-- Prove2me | Theorems.hex_ea.hex_1a.Thm_AndricaConjecture_andrica_asymptotic_gap
-- name    : AndricaConjecture.andrica_asymptotic_gap
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T13:57:02.315342+00:00
-- url     : https://prove2.me/theorems/ea1a39c4-ad19-5561-8cb6-ea63b8f56a49
-- title:
--   Asymptotic gap form of Andrica's conjecture
-- statement:
--   Let $p_n = \mathrm{Nat.nth}\,\mathrm{Prime}\,n$ be the $n$th prime in Mathlib's zero-based indexing, so that $p_0 = 2$, $p_1 = 3$, and so on, and let
--   $$B = 18\,361\,375\,334\,787\,046\,697$$
--   be the prime at which the 80th first-occurrence maximal prime gap begins. This theorem asserts the asymptotic gap form of Andrica's conjecture: for every $n$ with $p_n > B$,
--   $$p_{n+1} - p_n < 2\sqrt{p_n} + 1,$$
--   where the left-hand side is viewed as a real number and the square root is the nonnegative real square root.
--
--   Since
--   $$\sqrt{p_{n+1}} - \sqrt{p_n} = \frac{p_{n+1} - p_n}{\sqrt{p_{n+1}} + \sqrt{p_n}},$$
--   this is equivalent to the assertion that $\sqrt{p_{n+1}} - \sqrt{p_n} < 1$ for all sufficiently large primes. The finite range $p_n \le B$ is covered by the separate theorem `AndricaConjecture.andrica_up_to_maximal_gap_80`, a known computational verification.
--
--   The present statement is strictly weaker than the full conjecture because it excludes the finitely many primes up to $B$, but it remains open: the Baker--Harman--Pintz bound $p_{n+1} - p_n \ll p_n^{0.525}$ is weaker than the required $O(\sqrt{p_n})$ bound, and no unconditional gap estimate known today implies the inequality.
-- source:
--   Restriction of Dorin Andrica, Note on a conjecture in prime number theory, Studia Univ. Babeș-Bolyai Math. 31 (1986), no. 4, 44--48, https://zbmath.org/0623.10030, to primes beyond the verified range. The threshold is the start of the 80th first-occurrence maximal prime gap, as in the mission "Andrica's conjecture on $\sqrt{p_{n+1}}-\sqrt{p_n}$" and in Matt Visser, Variants on Andrica's conjecture with and without the Riemann hypothesis, Mathematics 6 (2018), no. 12, 289, §6, https://arxiv.org/abs/1804.02500.

import Mathlib

namespace AndricaConjecture
theorem andrica_asymptotic_gap (n : Nat)
    (hn : 18361375334787046697 < Nat.nth Nat.Prime n) :
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : Real) <
      2 * Real.sqrt (Nat.nth Nat.Prime n : Real) + 1 := by sorry
end AndricaConjecture
