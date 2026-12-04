-- Prove2me | Theorems.hex_dc.hex_e5.Thm_LefebvreLemmas_ineq_cos_le_quartic
-- name    : LefebvreLemmas.ineq_cos_le_quartic
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.195859+00:00
-- url     : https://prove2.me/theorems/dce53e49-36b3-5435-9da2-88cd099fcd36
-- title:
--   Cos le quartic
-- statement:
--   For every real $x$,
--   $$\cos x \le 1 - \frac{x^2}{2} + \frac{x^4}{24}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (fourth-order Taylor upper bound for cos).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by sorry

end LefebvreLemmas
