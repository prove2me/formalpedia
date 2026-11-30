-- Prove2me | Theorems.hex_fc.hex_db.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_weighted_diagonal_bound
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.weighted_diagonal_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:52:59.111636+00:00
-- url     : https://prove2.me/theorems/fcdb6d8f-1796-4b5a-add9-cd66e8f91fe6
-- title:
--   S5 AGlobal C2: weighted diagonal bound
-- statement:
--   The S5 AGlobal C2 construction uses the weighted diagonal bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L82-L96
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L82-L96

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.weighted_diagonal_bound {r theta : ℝ}
    (hr : 2 < r) {d : ℕ} (x e : Point d) (hx : x ≠ 0) :
    O3.lpPower r x ^ (2 * theta / r - 1) *
        (∑ i, |x i| ^ (r - 2) * e i ^ (2 : ℕ)) ≤
      O3.lpNorm r x ^ (2 * theta - 2) *
        O3.lpNorm r e ^ (2 : ℕ) := by sorry
