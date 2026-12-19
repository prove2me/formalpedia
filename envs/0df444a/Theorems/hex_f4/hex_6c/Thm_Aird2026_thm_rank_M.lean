-- Prove2me | Theorems.hex_f4.hex_6c.Thm_Aird2026_thm_rank_M
-- name    : Aird2026.thm_rank_M
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:44:23.510549+00:00
-- url     : https://prove2.me/theorems/f46c3cbb-fbd3-5785-8cb9-63a8570b457f
-- title:
--   Theorem 1.1 / 4.2: d(M_n(Z_m)) = d(GL_n(Z_m)) + omega(m)
-- statement:
--   For n, m >= 2, the monoid rank of M_n(Z_m) equals the rank of GL_n(Z_m) plus the number of prime divisors of m.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Theorem 1.1 and Theorem 4.2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem thm_rank_M (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    mrank (Mnm n m) = grank (GLnm n m) + omega m := by
  sorry

end Aird2026
