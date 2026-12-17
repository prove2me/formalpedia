-- Prove2me | Theorems.hex_e6.hex_97.Thm_Sublemma_OEIS_oeis_a392136
-- name    : Sublemma.OEIS.oeis_a392136
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T13:06:34.118195+00:00
-- url     : https://prove2.me/theorems/e6978193-a429-5f51-94ee-c90297f457e4
-- title:
--   OEIS A392136: Fourth column of A391957
-- statement:
--   # OEIS A392136: Fourth column of A391957
--
--   Source: https://oeis.org/A392136
--
--   A391957 is the irregular triangle of exponents of the primes in the prime factorization of
--   A391956(n), and A391956(n) = 1 / Product_{i = 1..n} w_i, where w_i are the Laguerre-Gauss
--   quadrature weights of degree n. The fourth prime is 7, so A392136(n) is the exponent of 7
--   in A391956(n). Offset 0; data begins 0,0,0,0,0,0,0,13,11,9,7,5,3,1,26,22,...
--
--   Conjecture (A.H.M. Smeets, Jan 05 2026, %F line of the entry):
--   "Conjecture: a(j*7^m + 7^(m-1)*k) = a(j*7^m) + k*(a(7^(m-1))
--    - 2*7^(m-1)*Sum_{i = 1..j} A373217(i)), 0 < k < 7, where a(j*7^m) = j*a(7^(m-1)) for j < 7."
--
--   Formalization notes.
--   * A391956(n) is taken in the closed form given in its entry (Vaclav Kotesovec, Jan 16 2026):
--     a(n) = Product_{k=1..n} k^(4*k - 2*n - 1), computed in the rationals with integer exponents.
--     Then A392136(n) = padicValRat 7 (A391956 n), the exponent of 7 (for n < 7 the triangle row
--     has fewer than four entries and the data lists 0, which this also gives).
--   * A373217(i) = 1 + (exponent of 7 in i), as in its entry.
--   * m >= 1 (so that 7^(m-1) is a power of 7), j >= 1, 0 < k < 7.
--   * The trailing clause as printed, a(j*7^m) = j*a(7^(m-1)), is a misprint: at m = 1, j = 1 it
--     reads a(7) = a(1), but the data give a(7) = 13 and a(1) = 0, and the main identity itself
--     needs a(1) = 0 (a(8) = 13 + (0 - 2) = 11). The entry's own program (in A391957) gives
--     a(j*7^m) = j*a(7^m) for a leading digit j, which is what is stated here, for 1 <= j < 7 and
--     all m >= 0.
-- source:
--   https://oeis.org/A392136

import Mathlib
import Definitions.hex_7e.hex_38.Def_Sublemma_Rem_oeis_a392136

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a392136 :
    (∀ m j k : ℕ, 1 ≤ m → 1 ≤ j → 0 < k → k < 7 →
      a (j * 7 ^ m + 7 ^ (m - 1) * k) =
        a (j * 7 ^ m) + (k : ℤ) * (a (7 ^ (m - 1)) -
          2 * 7 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 j, (A373217 i : ℤ))) ∧
    (∀ m j : ℕ, 1 ≤ j → j < 7 → a (j * 7 ^ m) = (j : ℤ) * a (7 ^ m)) := by sorry
end Sublemma.OEIS
