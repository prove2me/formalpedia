-- Prove2me | Theorems.hex_fe.hex_d0.Thm_CohenSelfridge1975_theorem_1
-- name    : CohenSelfridge1975.theorem_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:42:30.334175+00:00
-- url     : https://prove2.me/theorems/fed018c6-d281-50f6-915a-b5abb8e31770
-- title:
--   Cohen and Selfridge: an arithmetic progression of odd numbers avoiding 2^n ± p and p − 2^n
-- statement:
--   There are natural numbers $a$ and $d$ with $d>0$ such that every term $a+dm$ ($m\ge 0$) is odd, and for all $m,n\ge0$ and every prime $p$,
--   $$a+dm\ne 2^n+p,\qquad a+dm+2^n\ne p,\qquad a+dm+p\ne 2^n .$$
--
--   Here $x$ is a **sum or difference of a power of two and a prime** if $x=2^n+p$, $x=p-2^n$ or $x=2^n-p$ for some $n\ge0$ and prime $p$; the last two are written $x+2^n=p$ and $x+p=2^n$.
--
--   This is Theorem 1 of Cohen and Selfridge (1975).
-- source:
--   F. Cohen, J. L. Selfridge, Not every number is the sum or difference of two prime powers, Math. Comp. 29 (1975), 79-81, DOI 10.1090/S0025-5718-1975-0376583-0, https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0376583-0/ p. 79, Theorem 1; proof pp. 79-80.

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.Basic

namespace CohenSelfridge1975
theorem theorem_1 :
    ∃ a d : ℕ, 0 < d ∧ (∀ m : ℕ, Odd (a + d * m)) ∧
      ∀ m n p : ℕ, p.Prime →
        a + d * m ≠ 2 ^ n + p ∧ a + d * m + 2 ^ n ≠ p ∧ a + d * m + p ≠ 2 ^ n := by sorry
end CohenSelfridge1975
