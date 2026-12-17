-- Prove2me | Theorems.hex_dd.hex_51.Thm_Sublemma_OEIS_oeis_a025012
-- name    : Sublemma.OEIS.oeis_a025012
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:48.023642+00:00
-- url     : https://prove2.me/theorems/dd515dad-a5c4-5022-8eca-d752c04d0177
-- title:
--   OEIS A025012: Central heptanomial coefficients
-- statement:
--   # OEIS A025012: Central heptanomial coefficients
--
--   Source: https://oeis.org/A025012
--   Credit: Sudharsan Rajendiran
--
--   A025012(n) (offset 0) is the largest coefficient of `(1 + x + ... + x^6)^n`. R. J. Mathar
--   conjectured (Feb 21 2010) the D-finite recurrence
--   `3n(3n-1)(3n-2) a(n) + (41n^3 - 723n^2 + 1132n - 456) a(n-1)
--    + 7(-383n^3 + 2607n^2 - 5992n + 4608) a(n-2) + 49(-83n^3 + 1317n^2 - 6706n + 10512) a(n-3)
--    + 343(199n^3 - 2487n^2 + 10394n - 14496) a(n-4) + 2401(n-4)(43n^2 - 437n + 1116) a(n-5)
--    - 16807(n-4)(n-5)(5n-24) a(n-6) - 117649(n-5)(n-6)(n-4) a(n-7) = 0`;
--   T. D. Noe checked that it fits the 200 terms of the b-file.
--
--   Conventions: the largest coefficient is the supremum over the degrees `0..6n` of the
--   coefficients of the polynomial over `ℕ`. The recurrence is stated over `ℤ` for all `n ≥ 7`
--   (the range where every index `n - 7, ..., n` is a valid index).
-- source:
--   https://oeis.org/A025012

import Mathlib
import Definitions.hex_5e.hex_52.Def_Sublemma_Rem_oeis_a025012

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a025012 : ∀ n : ℕ, 7 ≤ n →
    3 * (n : ℤ) * (3 * n - 1) * (3 * n - 2) * a n
      + (41 * (n : ℤ) ^ 3 - 723 * n ^ 2 + 1132 * n - 456) * a (n - 1)
      + 7 * (-383 * (n : ℤ) ^ 3 + 2607 * n ^ 2 - 5992 * n + 4608) * a (n - 2)
      + 49 * (-83 * (n : ℤ) ^ 3 + 1317 * n ^ 2 - 6706 * n + 10512) * a (n - 3)
      + 343 * (199 * (n : ℤ) ^ 3 - 2487 * n ^ 2 + 10394 * n - 14496) * a (n - 4)
      + 2401 * ((n : ℤ) - 4) * (43 * n ^ 2 - 437 * n + 1116) * a (n - 5)
      - 16807 * ((n : ℤ) - 4) * (n - 5) * (5 * n - 24) * a (n - 6)
      - 117649 * ((n : ℤ) - 5) * (n - 6) * (n - 4) * a (n - 7) = 0 := by sorry
end Sublemma.OEIS
