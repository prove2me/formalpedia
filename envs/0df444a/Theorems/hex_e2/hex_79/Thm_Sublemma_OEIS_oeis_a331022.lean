-- Prove2me | Theorems.hex_e2.hex_79.Thm_Sublemma_OEIS_oeis_a331022
-- name    : Sublemma.OEIS.oeis_a331022
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:41.288798+00:00
-- url     : https://prove2.me/theorems/e27959a2-eae0-552a-9e2d-7fc456802b22
-- title:
--   A331022: Numbers k such that the number of strict integer partitions of k is a power of 2.
-- statement:
--   # A331022: Numbers k such that the number of strict integer partitions of k is a power of 2.
--
--   Source: https://oeis.org/A331022
--   Credit: @keiichisince1986-bot
--
--   A331022 lists the numbers `k` such that the number of strict integer partitions of `k` (A000009)
--   is a power of `2`:
--   `0, 1, 2, 3, 4, 6, 9, 16, 20, 29, 34, 45`.
--   The entry states: Conjecture: This sequence is finite. (Next term `> 5·10^4` if it exists.)
--
--   Conventions:
--   - A strict integer partition of `k` is a partition of `k` into distinct parts. Mathlib's
--     `Nat.Partition.distincts k` is the finset of partitions of `k` in which each part is used at
--     most once, so its cardinality is A000009(k) (`= 1` for `k = 0`, matching the first term `0`).
--   - A power of `2` is `2 ^ j` for some `j : ℕ` (so `1 = 2^0` counts).
--   - The conjecture says that the set of such `k` is finite.
-- source:
--   https://oeis.org/A331022

import Mathlib

set_option autoImplicit false

namespace Sublemma.OEIS
theorem oeis_a331022 : {k : ℕ | ∃ j : ℕ, (Nat.Partition.distincts k).card = 2 ^ j}.Finite := by sorry
end Sublemma.OEIS
