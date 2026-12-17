-- Prove2me | Theorems.hex_df.hex_90.Thm_Sublemma_OEIS_oeis_a321580
-- name    : Sublemma.OEIS.oeis_a321580
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:49.367776+00:00
-- url     : https://prove2.me/theorems/df9026a6-834b-59a0-b5f2-46f7a758687d
-- title:
--   A321580: Numbers k such that it is possible to reverse a deck of k cards by a sequence of
-- statement:
--   # A321580: Numbers k such that it is possible to reverse a deck of k cards by a sequence of
--   perfect Faro shuffles with cut.
--
--   Source: https://oeis.org/A321580
--   Credit: @esracummings31-blip
--
--   Conjecture (Jules Beauchamp, Oct 25 2026): a(n) = A014657(n+1) - 1, where A014657 lists the
--   numbers m that divide 2^k + 1 for some nonnegative k.
--
--   Conventions (following the OEIS programs and examples).
--   * A deck of k cards is a function `d : ℕ → ℕ` read at positions 0, ..., k-1; it starts as
--     `fun i => i + 1` (cards 1..k) and the reversed deck has card `k - i` at position i.
--   * One shuffle puts the cards at (0-based) odd positions first, then those at even positions,
--     each in order (Python: `shuffled[1::2] + shuffled[0::2]`): the new card at position i is the old
--     card at position 2i+1 when i < k/2 (floor), and at position 2(i - k/2) otherwise.
--   * "Possible by a sequence of shuffles" means after some number j >= 1 of shuffles.
--   * Both sequences have offset 1 and are listed in increasing order (`Nat.nth`).
-- source:
--   https://oeis.org/A321580

import Mathlib
import Definitions.hex_b7.hex_e5.Def_Sublemma_Rem_oeis_a321580

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a321580 : ∀ n : ℕ, 1 ≤ n → a n = A014657 (n + 1) - 1 := by sorry
end Sublemma.OEIS
