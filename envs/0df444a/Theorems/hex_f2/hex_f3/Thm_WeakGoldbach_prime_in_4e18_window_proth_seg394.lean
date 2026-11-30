-- Prove2me | Theorems.hex_f2.hex_f3.Thm_WeakGoldbach_prime_in_4e18_window_proth_seg394
-- name    : WeakGoldbach.prime_in_4e18_window_proth_seg394
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-09T13:20:19.165916+00:00
-- url     : https://prove2.me/theorems/f2f35fe5-06e4-4361-bf76-d908be3f2fb7
-- title:
--   Prime in every window $(x,x+4\cdot10^{18})$: Proth ladder segment 394 of 782
-- statement:
--   For every natural number $x$ with
--
--   $$
--   50255756640679874147647489\le x< 50383633875084079955705857,
--   $$
--
--   there exists a prime $p$ with $x<p<x+4\cdot 10^{18}$.
--
--   Role: this is segment $394$ of $782$ consecutive segments covering $4\cdot10^{18}\le x\le 10^{26}$, the finite verification behind the parent node `WeakGoldbach.prime_in_4e18_window_4e18_to_1e26` (a prime in every window $(x,x+4\cdot10^{18})$ for $4\cdot10^{18}\le x\le10^{26}$). The segments meet end to end: segment $k$'s upper endpoint is segment $k+1$'s lower endpoint, the first lower endpoint is at most $4\cdot10^{18}$ and the last upper endpoint exceeds $10^{26}$. Both endpoints are primes of the form $k\cdot 2^{44}+1$ from a ladder of such primes with consecutive differences below $4\cdot10^{18}$.
--
--   **Formalization Note** The segment endpoints are the exact ladder primes produced by the certificate; the statement is unconditional and finite (it concerns only primes below $50383637875084079955705857$).
-- source:
--   H. A. Helfgott and D. J. Platt, Numerical verification of the ternary Goldbach conjecture up to 8.875e30, arXiv:1305.3062v2, https://arxiv.org/abs/1305.3062, Section 4 (the prime ladder with consecutive gaps below 4e18, the source cited by the parent node); primality by Proth's theorem (F. Proth, Comptes rendus 87 (1878), p. 926). Finite verification of the range 4e18 <= x <= 1e26, ladder certificate segment 394 of 782

import Mathlib.Data.Nat.Prime.Defs

namespace WeakGoldbach

theorem prime_in_4e18_window_proth_seg394 (x : ℕ)
    (hxl : 50255756640679874147647489 ≤ x) (hx : x < 50383633875084079955705857) :
    ∃ p : ℕ, x < p ∧ p < x + 4 * 10 ^ 18 ∧ Nat.Prime p := by sorry

end WeakGoldbach
