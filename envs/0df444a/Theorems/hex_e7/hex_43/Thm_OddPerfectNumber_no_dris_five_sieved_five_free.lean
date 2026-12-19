-- Prove2me | Theorems.hex_e7.hex_43.Thm_OddPerfectNumber_no_dris_five_sieved_five_free
-- name    : OddPerfectNumber.no_dris_five_sieved_five_free
-- status  : Open
-- author  : @frederico.cancado
-- created : 2026-12-18T16:27:35.400061+00:00
-- url     : https://prove2.me/theorems/e743884c-1354-5364-81b6-ff54a97d6b41
-- title:
--   Dris at exponent five when $5\nmid pm$, with restrictions at $7$ and $11$
-- statement:
--   Let $p$ be a prime with $p\ne2$ and $p\equiv1\pmod4$. Let $m$ be an odd natural number with $p\nmid m$. Suppose $s\ge2$ is odd and is not a square, and some prime $\ell\ne3$ satisfies
--
--   $$\ell\mid p^4+p^2+1,\qquad v_\ell(s)\ \text{odd}.$$
--
--   Assume also that $3\mid m$ and $p\ne5$. Suppose that $p\not\equiv1\pmod7$ implies $7\mid m$, that
--
--   $$5\nmid pm,\qquad p\not\equiv4\pmod5,$$
--
--   and if both $7$ and $11$ divide $m$, then
--
--   $$9\mid m,\quad49\mid m,\quad1331\mid m,\quad13\nmid pm,\quad19\nmid pm.$$
--
--   Show that the two equations
--
--   $$2m^2=\sigma(p^5)s,\qquad \sigma(m^2)=p^5s$$
--
--   cannot hold simultaneously. Here $\sigma$ is the sum of the positive divisors.
--
--   This is the complementary open case. Its restrictions at $7$ and $11$ leave the possibilities where one or both are absent from $m$.
-- source:
--   Prove2Me, Odd Perfect Number Conjecture, https://prove2.me/theorems/7f2be7d3-65d8-4bde-bc7d-dc1c33bdea5c , OddPerfectNumber.no_dris_five_s_ge_two_not_even_nonsq_odd_val_prime, displayed pair of Dris equations, exponent 5. Open subcase of the cited theorem with 5 not dividing pm. Restrictions from OddPerfectNumber.six_block_prime_sieve at t=0.

import Mathlib

namespace OddPerfectNumber

theorem no_dris_five_sieved_five_free (p m s : Nat) (hp : p.Prime)
    (hp2 : p != 2) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hs2 : 2 ≤ s)
    (hs_not_even : ¬ Even s) (hs_nsq : ¬ ∃ r, s = r ^ 2)
    (hl : ∃ ℓ : Nat, ℓ.Prime ∧ ℓ ≠ 3 ∧ ℓ ∣ p ^ 4 + p ^ 2 + 1 ∧ Odd (padicValNat ℓ s))
    (hd3 : 3 ∣ m) (hp5 : p ≠ 5) (hn5 : ¬5 ∣ p*m) (hr5 : p % 5 ≠ 4) (h7 : p % 7 ≠ 1 → 7 ∣ m)
    (h711 : 7 ∣ m → 11 ∣ m → 9 ∣ m ∧ 49 ∣ m ∧ 1331 ∣ m ∧ ¬13 ∣ p*m ∧ ¬19 ∣ p*m) :
    ¬ (2 * m ^ 2 = (∑ d ∈ (p ^ 5).divisors, d) * s ∧
      (∑ d ∈ (m ^ 2).divisors, d) = p ^ 5 * s) := by sorry

end OddPerfectNumber
