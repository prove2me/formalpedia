-- Prove2me | Theorems.hex_e8.hex_16.Thm_V7_Stage6StrictDeterministic_strictHardFamily_eq_hardValue
-- name    : V7.Stage6StrictDeterministic.strictHardFamily_eq_hardValue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:26:55.131807+00:00
-- url     : https://prove2.me/theorems/e8167ff1-c377-575c-99e7-7a8de6af6b73
-- title:
--   Stage6 Strict Deterministic: strict Hard Family eq hard Value
-- statement:
--   The Stage6 Strict Deterministic construction uses the strict Hard Family eq hard Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L20-L22
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L20-L22

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.strictHardFamily_eq_hardValue (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) :
    strictHardFamily eps x0 H x = hardValue eps H (x 0 - x0 0) := by sorry
