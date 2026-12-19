-- Prove2me | Theorems.hex_f6.hex_2c.Thm_AbcLean_Goal_abc
-- name    : AbcLean.Goal.abc
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-19T13:00:42.298371+00:00
-- url     : https://prove2.me/theorems/f62c79d3-dd6f-5376-bd3b-bcd0e9c5c39f
-- title:
--   The $abc$ conjecture (Masser-Oesterle)
-- statement:
--   The **`abc` conjecture** of Masser and Oesterlé (1985) bounds the largest term of an additive relation between coprime integers in terms of the primes that divide the three terms.
--
--   For a positive integer `n`, write
--
--   $$
--   \operatorname{rad}(n) \;=\; \prod_{p \,\mid\, n} p
--   $$
--
--   for its **radical**, the product of the distinct prime divisors of `n`. Let `a`, `b` and `c` be positive integers satisfying `a + b = c` and `\gcd(a,b) = 1`. The conjecture asserts that for every real `\varepsilon > 0` there is a constant `K`, depending only on `\varepsilon`, such that
--
--   $$
--   c \;\le\; K \cdot \operatorname{rad}(abc)^{1+\varepsilon}.
--   $$
--
--   No value, sign condition or effectivity is asserted for `K`; only its existence for each fixed `\varepsilon`. Because `\operatorname{rad}(abc)` counts each prime divisor of `abc` exactly once, the inequality says that the only way to make `c` large is to make `abc` divisible by large primes. The statement is equivalent to the assertion that for each `\varepsilon > 0` only finitely many coprime triples `a + b = c` satisfy `c > \operatorname{rad}(abc)^{1+\varepsilon}`, and it implies, among many other results, the asymptotic form of Fermat's last theorem, Szpiro's conjecture for elliptic curves, and the finiteness of the solution set of a long list of Diophantine equations.
--
--   **Formalization Note** The statement is the release's own declaration `Statements.abc`, copied verbatim. Lean's `radical` is Mathlib's `UniqueFactorizationMonoid.radical`, the product of the distinct prime factors of an element of a unique factorization monoid; it is applied to the natural number `a * b * c` and coerced to the reals before the real exponent `1 + \varepsilon` is taken. Coprimality is `a.Coprime b` alone: the third term is not separately required to be coprime to the other two, which is equivalent here because `a + b = c` and `\gcd(a,b)=1` force `\gcd(a,c) = \gcd(b,c) = 1`. The hypotheses are satisfiable (`1 + 2 = 3`) and `abc` is never zero, so the radical is never evaluated at a junk value.
-- source:
--   https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/Statements.lean#L66-L71 - abc-lean (https://github.com/lsernau/abc-lean), commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Apache-2.0, (c) 2026 Anthropic, PBC; a rewriting of the public Lean release of Alpoge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/). The Lean text and its comments were written by Claude (AI); the simplification is by Luke Sernau, with Claude.

import Mathlib
open UniqueFactorizationMonoid

namespace AbcLean.Goal
theorem abc :
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) := by sorry
end AbcLean.Goal
