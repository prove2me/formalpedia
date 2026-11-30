-- Prove2me | Theorems.hex_e2.hex_5c.Thm_syracuse_descends_range_1445542_1447542
-- name    : syracuse_descends_range_1445542_1447542
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T21:50:31.152644+00:00
-- url     : https://prove2.me/theorems/e25cbaab-0921-444e-8928-cee8a31e3d83
-- title:
--   Syracuse descent for odd numbers between 1445542 and 1447542
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. For every odd $m$ with $1445542 \le m \le 1447542$, some iterate of $T$ falls strictly below $m$:
--   $$\exists\, t \ge 0 : \quad T^t(m) < m .$$
--
--   This is a descent statement rather than a convergence statement — nothing is claimed about where the orbit eventually goes, only that it dips below its starting point — and that is precisely the strength cycle exclusion needs, since the minimum of a nontrivial cycle can never descend.
--
--   Each orbit is followed only until its first drop below $1445542$, which is automatically below $m$, instead of all the way to $1$. Half the range needs no orbit data at all: if $m \equiv 1 \pmod 4$ then $4 \mid 3m+1$, so $T(m) \le (3m+1)/4 < m$ in a single step. Only the residues $m \equiv 3 \pmod 4$ require explicit data, here $2928$ step facts.
--
--   This lemma is one stage of a ladder raising the cycle-minimum threshold from $1166400$ to $1505449$. The stages are mutually independent — none imports another — so they may be checked in any order or concurrently.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; descent range [1445542, 1447542], one independent stage of the ladder raising the cycle-minimum threshold from 1166400 to 1505449.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_descends_range_1445542_1447542 (m : ℕ) (hlo : 1445542 ≤ m) (hhi : m ≤ 1447542) (hodd : Odd m) :
    ∃ t : ℕ, syracuseStep^[t] m < m := by sorry
