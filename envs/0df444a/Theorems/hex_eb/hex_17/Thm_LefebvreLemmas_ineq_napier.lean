-- Prove2me | Theorems.hex_eb.hex_17.Thm_LefebvreLemmas_ineq_napier
-- name    : LefebvreLemmas.ineq_napier
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:01.220562+00:00
-- url     : https://prove2.me/theorems/eb171f0f-62c5-5d3b-96da-aeff9a7e0e82
-- title:
--   Napier
-- statement:
--   For reals $0 < a < b$,
--   $$a < \frac{b - a}{\log b - \log a} < b.$$
--   (Napier's inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Napier's inequality. Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_napier (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    a < (b - a) / (Real.log b - Real.log a) ∧ (b - a) / (Real.log b - Real.log a) < b := by sorry

end LefebvreLemmas
