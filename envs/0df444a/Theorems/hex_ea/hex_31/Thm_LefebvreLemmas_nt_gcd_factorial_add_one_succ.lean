-- Prove2me | Theorems.hex_ea.hex_31.Thm_LefebvreLemmas_nt_gcd_factorial_add_one_succ
-- name    : LefebvreLemmas.nt_gcd_factorial_add_one_succ
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:47.781587+00:00
-- url     : https://prove2.me/theorems/ea31449c-850f-58b2-be5e-171a90917d82
-- title:
--   Gcd factorial add one succ
-- statement:
--   For every integer $n \ge 1$, $\gcd(n! + 1,\,(n+1)! + 1) = 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Consecutive `k! + 1` are coprime.** For every `n ≥ 1`, `gcd(n! + 1, (n + 1)! + 1) = 1` (for `n = 0` both numbers equal `2`). -/
theorem nt_gcd_factorial_add_one_succ (n : ℕ) (hn : 0 < n) : Nat.gcd (n.factorial + 1) ((n + 1).factorial + 1) = 1 := by
  sorry

end LefebvreLemmas
