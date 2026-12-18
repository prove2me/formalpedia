-- Prove2me | Theorems.hex_e0.hex_95.Thm_SixFactorialWilsonDoubling
-- name    : SixFactorialWilsonDoubling
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T20:59:41.578723+00:00
-- url     : https://prove2.me/theorems/e095b84c-f799-55ae-aa0f-3e07345abca4
-- title:
--   Wilson reflection doubles factorial solutions from the class 1 modulo 6
-- statement:
--   For a prime $p>3$, let $S$ be a finite set of natural numbers satisfying
--   $$i\equiv1\pmod6,\qquad i!\equiv1\pmod p\qquad(i\in S).$$
--   There are at least $2|S|$ distinct positive indices below $p$ whose factorials are congruent to one modulo $p$.
--
--   In particular, let $1<a<b$ with both indices congruent to one modulo six. Every prime divisor of
--   $$\gcd(a!-1,b!-1)$$
--   admits six such indices including $1$ and $p-2$. The primes $823$ and $971$ are explicit examples.
--
--   **Conditional consequence.** If the displayed gcd exceeds one for pairs of this kind with arbitrarily large $b$, then infinitely many primes admit six such indices. The existence of those unbounded pairs remains a hypothesis.
-- source:
--   SixFactorials.lean, SixFactorials.double_hits, six_mod_six, unbounded_of_gcd, example823 and example971. Motivated by the Wilson reflection argument in Agustín-Aquino and Hernández Santiago, Infinite tetrads of congruent factorials, Main Theorem (https://github.com/octavioalberto/tetrads). Related problem https://www.erdosproblems.com/1056.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

theorem SixFactorialWilsonDoubling :
    let hit := fun p n : ℕ => (n.factorial : ZMod p) = 1
    let six := fun p : ℕ => ∃ a b c d : ℕ,
      1 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p - 2 ∧ p - 2 < p ∧
      hit p 1 ∧ hit p a ∧ hit p b ∧ hit p c ∧ hit p d ∧ hit p (p-2)
    (∀ p : ℕ, p.Prime → 3 < p → ∀ S : Finset ℕ,
      (∀ i ∈ S, i % 6 = 1 ∧ p ∣ i.factorial - 1) →
      ∃ T : Finset ℕ, T.card = 2 * S.card ∧ ∀ j ∈ T, 1 ≤ j ∧ j < p ∧ hit p j) ∧
    (∀ p a b : ℕ, p.Prime → 1 < a → a < b → a % 6 = 1 → b % 6 = 1 →
      p ∣ Nat.gcd (a.factorial - 1) (b.factorial - 1) → six p) ∧
    ((∀ N : ℕ, ∃ a b : ℕ, 1 < a ∧ a < b ∧ N < b ∧ a % 6 = 1 ∧ b % 6 = 1 ∧
      1 < Nat.gcd (a.factorial - 1) (b.factorial - 1)) →
      ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ six p) ∧
    six 823 ∧ six 971 := by sorry
