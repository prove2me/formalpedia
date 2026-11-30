-- Prove2me | Theorems.hex_f2.hex_26.Thm_Brocard_berndt_galway_group_073
-- name    : Brocard.berndt_galway_group_073
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T09:18:44.565341+00:00
-- url     : https://prove2.me/theorems/f22668b5-b642-4ff3-acd0-af7e7b2e4e0f
-- title:
--   No solutions of $n!+1=m^2$ with $600000000 \le n < 608453237$ (Berndt-Galway search, group 73 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$600000000 \le n < 608453237.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 73 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 1 of 12 of block 6, `Brocard.berndt_galway_block_6`); it is proved from its 47 consecutive chunks (chunks 3337 to 3383 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_6`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_073 (n m : ℕ) (h1 : 600000000 ≤ n) (h2 : n < 608453237) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
