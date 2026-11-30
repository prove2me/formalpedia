-- Prove2me | Theorems.hex_e3.hex_22.Thm_Sendov_norm_sq_add_real_mul
-- name    : Sendov.norm_sq_add_real_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:53:18.063791+00:00
-- url     : https://prove2.me/theorems/e322399b-d457-5bdc-a3ec-bf5c9b7928fa
-- title:
--   Sendov: norm sq add real mul
-- statement:
--   `‖a + s v‖² = a² + 2 a s Re v + s² ‖v‖²` for real `a`, `s`.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Analytic/Polar.lean#L158-L163
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Analytic/Polar.lean#L158-L163

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_91.hex_96.Def_Sendov_Analytic_Maclaurin
import Definitions.hex_f4.hex_47.Def_Sendov_Reduction_Setup
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
set_option autoImplicit false
open Sendov
open Polynomial MeasureTheory

theorem Sendov.norm_sq_add_real_mul (a s : ℝ) (v : ℂ) :
    ‖(a : ℂ) + (s : ℂ) * v‖ ^ 2 = a ^ 2 + 2 * a * s * v.re + s ^ 2 * ‖v‖ ^ 2 := by sorry
