-- Prove2me | Theorems.hex_ef.hex_ee.Thm_O3_belowWeight_eq
-- name    : O3.belowWeight_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:34:10.161412+00:00
-- url     : https://prove2.me/theorems/efeef8b2-114e-475f-b081-e2776d9b4db1
-- title:
--   O3: below Weight eq
-- statement:
--   Closed form `A_N = M⁻¹ (1-tau)^(-(N-1))`, written as division.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L165-L179
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L165-L179

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowWeight_eq {M tau : ℝ} (htau : tau ≠ 1) :
    ∀ {N : ℕ}, 1 ≤ N →
      belowWeight M tau N = (1 / M) / (1 - tau) ^ (N - 1) := by sorry
