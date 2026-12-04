-- Prove2me | Theorems.hex_f1.hex_a2.Thm_LefebvreLemmas_ineq_one_add_inv_pow_bounds
-- name    : LefebvreLemmas.ineq_one_add_inv_pow_bounds
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:02.889069+00:00
-- url     : https://prove2.me/theorems/f1a29338-1632-5f61-9d92-03a5d84ce0d6
-- title:
--   One add inv pow bounds
-- statement:
--   For every integer $n \ge 1$,
--   $$2 \le \Big(1 + \frac{1}{n}\Big)^{n} < 3.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (Bernoulli inequality and 1 + t <= e^t).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_one_add_inv_pow_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ (1 + 1 / (n : ℝ)) ^ n ∧ (1 + 1 / (n : ℝ)) ^ n < 3 := by sorry

end LefebvreLemmas
