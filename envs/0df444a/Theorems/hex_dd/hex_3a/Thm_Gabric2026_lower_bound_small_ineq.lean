-- Prove2me | Theorems.hex_dd.hex_3a.Thm_Gabric2026_lower_bound_small_ineq
-- name    : Gabric2026.lower_bound_small_ineq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:55:19.575962+00:00
-- url     : https://prove2.me/theorems/dd3a4e39-6a78-5b44-a420-f9698e2e442c
-- title:
--   Section 3.3: the inequality for k <= n < 4(k-1)
-- statement:
--   If 2 <= k <= n < 4(k-1), then (log 2 / (log 2 + 4^(2/3))) (log k! + (k-1)^(1/3) n^(2/3)) <= log k!.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 3.3

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lower_bound_small_ineq (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < 4 * (k - 1)) :
    Real.log 2 / (Real.log 2 + (4 : ℝ) ^ ((2 : ℝ) / 3)) * (Real.log (k.factorial : ℝ) + B k n)
      ≤ Real.log (k.factorial : ℝ) := by
  sorry

end Gabric2026
