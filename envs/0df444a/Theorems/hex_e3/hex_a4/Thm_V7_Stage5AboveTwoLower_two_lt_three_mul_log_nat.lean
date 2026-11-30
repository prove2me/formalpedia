-- Prove2me | Theorems.hex_e3.hex_a4.Thm_V7_Stage5AboveTwoLower_two_lt_three_mul_log_nat
-- name    : V7.Stage5AboveTwoLower.two_lt_three_mul_log_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:46:43.567017+00:00
-- url     : https://prove2.me/theorems/e3a40a2d-b632-4ebd-bf18-1b5eef641bbf
-- title:
--   Stage5 Above Two Lower: two lt three mul log nat
-- statement:
--   The Stage5 Above Two Lower construction uses the two lt three mul log nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L12-L20
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L12-L20

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.two_lt_three_mul_log_nat {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) < 3 * Real.log d := by sorry
