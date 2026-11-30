-- Prove2me | Theorems.hex_e0.hex_f2.Thm_V7_Stage8Main_selectedAmort_pos
-- name    : V7.Stage8Main.selectedAmort_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:15:02.033833+00:00
-- url     : https://prove2.me/theorems/e0f2e22a-f339-5733-ad96-d885a3cb76c0
-- title:
--   Stage8 Main: selected Amort pos
-- statement:
--   The Stage8 Main construction uses the selected Amort pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean#L22-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean#L22-L26

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
set_option autoImplicit true
open V7 V7.Stage8Main
open scoped BigOperators

theorem V7.Stage8Main.selectedAmort_pos (p : ℝ) (hp : 1 < p) :
    0 < selectedAmort p hp := by sorry
