-- Prove2me | Theorems.hex_e2.hex_85.Thm_Helfgott_sqrt_pi_bounds_book
-- name    : Helfgott.sqrt_pi_bounds_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:39:13.586056+00:00
-- url     : https://prove2.me/theorems/e285d17a-733e-54d4-b6cd-c0efc5351919
-- title:
--   Decimal bounds for $\sqrt\pi$
-- statement:
--   $1.77245\le\sqrt\pi\le1.77246$, obtained by squaring from the decimal bounds $\pi>3.1415926$ and $\pi<3.1415927$.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherel.sqrt_pi_bounds

import Mathlib
open Real MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem sqrt_pi_bounds_book : 1.77245 ≤ √π ∧ √π ≤ 1.77246 := by sorry

end Helfgott
