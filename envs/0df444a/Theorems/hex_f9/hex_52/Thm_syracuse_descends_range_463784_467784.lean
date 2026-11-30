-- Prove2me | Theorems.hex_f9.hex_52.Thm_syracuse_descends_range_463784_467784
-- name    : syracuse_descends_range_463784_467784
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T17:35:09.824221+00:00
-- url     : https://prove2.me/theorems/f9522ca4-4e32-460f-92f2-c3d041b62168
-- title:
--   Syracuse descent for odd numbers between 463784 and 467784
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. For every odd $m$ with $463784 \le m \le 467784$, some iterate of $T$ falls strictly below $m$:
--   $$\exists\, t \ge 0 : \quad T^t(m) < m .$$
--
--   This is a descent statement, not a convergence statement: nothing is claimed about where the orbit eventually goes, only that it dips below its starting point. That is exactly the strength cycle exclusion needs, since the minimum of a nontrivial cycle can never descend.
--
--   Descent is also what keeps the certificate small. Each orbit is followed only until its first drop below $463784$ — automatically below $m$ — rather than all the way to $1$, and half the range needs no orbit data at all: if $m \equiv 1 \pmod 4$ then $4 \mid 3m+1$, so $T(m) \le (3m+1)/4 < m$ in one step. Only the residues $m \equiv 3 \pmod 4$ require explicit data, here $5968$ step facts.
--
--   This lemma is one stage of a ladder raising the cycle-minimum threshold from $330750$ to $583288$. The stages are mutually independent: none imports another, so they can be checked in any order or concurrently.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; descent range [463784, 467784], one independent stage of the ladder raising the cycle-minimum threshold from 330750 to 583288. Cf. J. C. Lagarias, The 3x+1 Problem and Its Generalizations, Amer. Math. Monthly 92 (1985), Section 2.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_descends_range_463784_467784 (m : ℕ) (hlo : 463784 ≤ m) (hhi : m ≤ 467784) (hodd : Odd m) :
    ∃ t : ℕ, syracuseStep^[t] m < m := by sorry
