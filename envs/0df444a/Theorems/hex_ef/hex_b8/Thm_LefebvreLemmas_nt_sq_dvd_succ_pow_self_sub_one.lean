-- Prove2me | Theorems.hex_ef.hex_b8.Thm_LefebvreLemmas_nt_sq_dvd_succ_pow_self_sub_one
-- name    : LefebvreLemmas.nt_sq_dvd_succ_pow_self_sub_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:05:57.259004+00:00
-- url     : https://prove2.me/theorems/efb81b05-9f1d-53c3-a400-afedc86ea646
-- title:
--   Sq dvd succ pow self sub one
-- statement:
--   For every natural number $n$, $n^2 \mid (n+1)^n - 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`n²` divides `(n + 1)ⁿ - 1`.** For every natural number `n`, `n ^ 2 ∣ (n + 1) ^ n - 1` (the truncated subtraction is harmless since `(n + 1) ^ n ≥ 1`). -/
theorem nt_sq_dvd_succ_pow_self_sub_one (n : ℕ) : n ^ 2 ∣ (n + 1) ^ n - 1 := by
  sorry

end LefebvreLemmas
