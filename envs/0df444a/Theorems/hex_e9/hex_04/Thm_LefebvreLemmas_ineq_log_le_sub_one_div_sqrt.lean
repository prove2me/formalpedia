-- Prove2me | Theorems.hex_e9.hex_04.Thm_LefebvreLemmas_ineq_log_le_sub_one_div_sqrt
-- name    : LefebvreLemmas.ineq_log_le_sub_one_div_sqrt
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.441955+00:00
-- url     : https://prove2.me/theorems/e904b83e-3f0d-5a28-a12c-6df747d2f7a4
-- title:
--   Log le sub inv sqrt
-- statement:
--   For every real $x \ge 1$,
--   $$\log x \le \frac{x - 1}{\sqrt{x}}.$$
--   (Equivalently, the geometric mean of $1$ and $x$ is at most their logarithmic mean.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (geometric-logarithmic mean inequality).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_log_le_sub_one_div_sqrt (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ (x - 1) / Real.sqrt x := by sorry

end LefebvreLemmas
