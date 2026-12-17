-- Prove2me | Theorems.hex_e4.hex_03.Thm_Sublemma_OEIS_oeis_a002123
-- name    : Sublemma.OEIS.oeis_a002123
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.095418+00:00
-- url     : https://prove2.me/theorems/e4036779-df45-56b1-b898-8a6efc0b32a5
-- title:
--   OEIS A002123
-- statement:
--   # OEIS A002123
--
--   Source: https://oeis.org/A002123
--   Credit: @JensFred
--
--   The OEIS title prints minus signs before the previous terms, but that sign
--   conflicts with the supplied values and the Haskell recurrence on the source
--   page. This statement uses the recurrence from that program:
--   a(n) + sum_{q odd prime, q < n} a(n-q) is n when n is prime and 0 otherwise.
--   At n=6 the previous terms sum to 3, so the table gives a(6)=-3.
--   The minus sign printed in the title would instead give a(6)=3.
--   The source sequence has offset 1, with a(1)=a(2)=0. To make it a unique
--   function on all of ℕ, this statement explicitly extends it by a(0)=0.
-- source:
--   https://oeis.org/A002123

import Mathlib
import Definitions.hex_db.hex_ec.Def_Sublemma_Rem_oeis_A002123

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a002123 : ∃! a : ℕ → ℤ, IsA002123 a := by sorry
end Sublemma.OEIS
