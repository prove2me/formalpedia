-- Prove2me | Theorems.hex_ea.hex_e4.Thm_Sublemma_OEIS_oeis_a089941
-- name    : Sublemma.OEIS.oeis_a089941
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:24.186763+00:00
-- url     : https://prove2.me/theorems/eae467e1-bc8d-5a9b-8c90-2ad50ac4ce6d
-- title:
--   Mathar's recurrence for the row sums of A089940
-- statement:
--   # Mathar's recurrence for the row sums of A089940
--   Sources: https://oeis.org/A089941 and https://oeis.org/A089940
--   Credit: @rgoldman73-dev (Codex).
--
--   The sequence is defined by its original finite binomial sum, not by the
--   conjectured recurrence. The source has offset zero. We state the recurrence
--   for n≥5, where every referenced index is nonnegative, and retain its factor
--   n+6. Coefficients are integers, so subtraction is not truncated.
-- source:
--   https://oeis.org/A089941

import Mathlib
import Definitions.hex_56.hex_fe.Def_Sublemma_Rem_oeis_a089941

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a089941 : ∀ n : ℕ, 5 ≤ n →
    (n:ℤ)*(n+6)*(n-5)*a n - (n+6)*(n^2-3*n-6)*a (n-1) -
      2*(n+6)*(3*n^2-20*n+27)*a (n-2) +
      (n+6)*(3*n^2-19*n+36)*a (n-3) +
      2*(4*n-15)*(n-3)*(n+6)*a (n-4) +
      4*(n-3)*(n-4)*(n+6)*a (n-5) = 0 := by sorry
end Sublemma.OEIS
