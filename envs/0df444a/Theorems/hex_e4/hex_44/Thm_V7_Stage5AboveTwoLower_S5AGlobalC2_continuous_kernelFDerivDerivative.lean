-- Prove2me | Theorems.hex_e4.hex_44.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_kernelFDerivDerivative
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_kernelFDerivDerivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:43.090874+00:00
-- url     : https://prove2.me/theorems/e4442981-eea0-4a9d-9cb2-373dd94c321a
-- title:
--   S5 AGlobal C2: continuous kernel FDeriv Derivative
-- statement:
--   The S5 AGlobal C2 construction uses the continuous kernel FDeriv Derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L12-L17
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L12-L17

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_kernelFDerivDerivative {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    Continuous (kernelFDerivDerivative (d := d) r theta) := by sorry
