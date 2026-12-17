-- Prove2me | Theorems.hex_ed.hex_70.Thm_Sublemma_OEIS_oeis_a389614
-- name    : Sublemma.OEIS.oeis_a389614
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:29.957279+00:00
-- url     : https://prove2.me/theorems/ed708048-626c-572b-acf1-fec6549876bd
-- title:
--   OEIS A389614
-- statement:
--   # OEIS A389614
--
--   `a(n) = 2*n^2 + 1 - (m*n - 3*m*(m+1)/2)`, where `m = floor(n/3)`.
--
--   Conjecture (Cutler and Sloane):
--   The maximum number of regions formed by drawing `n` Tbars is `a(n)`.
-- source:
--   https://oeis.org/A389614

import Mathlib
import Definitions.hex_d2.hex_38.Def_Sublemma_Rem_oeis_A389614

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a389614 : ∀ n : ℕ,
    a n = 2 * n ^ 2 + 1 -
      ((n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2) := by sorry
end Sublemma.OEIS
