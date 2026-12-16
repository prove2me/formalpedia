-- Prove2me | Theorems.hex_e9.hex_6c.Thm_Aird2026_cor_proj_comparison_odd
-- name    : Aird2026.cor_proj_comparison_odd
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:53:20.865795+00:00
-- url     : https://prove2.me/theorems/e96c1418-11e8-590a-8d39-2a8112991f9f
-- title:
--   Corollary 5.2: the projective ranks for odd n >= 3
-- statement:
--   For odd n >= 3 and m >= 2, d(PGL_n(Z_m)) = max{2, max_{q | n} c_q(m)} and d(PM_n(Z_m)) is that value plus omega(m).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Corollary 5.2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem cor_proj_comparison_odd (n m : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (ho : Odd n) :
    grank (PGLnm n m) = max 2 (n.primeFactors.sup (fun q => cq q m)) ∧
      mrank (PMnm n m) = max 2 (n.primeFactors.sup (fun q => cq q m)) + omega m := by
  sorry

end Aird2026
