-- Prove2me | Theorems.hex_ef.hex_27.Thm_Sublemma_OEIS_oeis_a292782
-- name    : Sublemma.OEIS.oeis_a292782
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:09.221478+00:00
-- url     : https://prove2.me/theorems/ef273521-7e41-5c6b-9185-331422910a1b
-- title:
--   Two divisibilities for A292782
-- statement:
--   # Two divisibilities for A292782
--
--   Vladimir Shevelev's sequence is E(2n,n)/2 with the Euler-polynomial
--   convention of the entry. Its independently listed finite alternating
--   power sum defines the same integer for n≥1. The k=0 summand vanishes
--   in this range. The divisors below are natural numbers cast to integers.
--
--   Source: https://oeis.org/A292782 (OEIS Foundation, CC BY-SA 4.0).
--   Credit: @Solitude1312
-- source:
--   https://oeis.org/A292782 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib
import Definitions.hex_fe.hex_d5.Def_Sublemma_Rem_oeis_a292782

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a292782 : ∀ n : ℕ, 2 ≤ n →
    (((n * (n - 1) / 2 : ℕ) : ℤ) ∣ a n) ∧
    (Odd n → ((n ^ 2 * (n - 1) / 2 : ℕ) : ℤ) ∣ a n) := by sorry
end Sublemma.OEIS
