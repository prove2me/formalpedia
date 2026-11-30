-- Prove2me | Theorems.hex_f4.hex_95.Thm_V7_Stage6StrictDeterministic_strictHard_convex
-- name    : V7.Stage6StrictDeterministic.strictHard_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:33:11.94399+00:00
-- url     : https://prove2.me/theorems/f495bbfd-5a58-5373-83bf-bb4888fb6f04
-- title:
--   Stage6 Strict Deterministic: strict Hard convex
-- statement:
--   The Stage6 Strict Deterministic construction uses the strict Hard convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L66-L83
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L66-L83

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.strictHard_convex {eps H : ℝ} (x0 : StrictPoint)
    (heps : 0 < eps) (hH : 0 < H) :
    O3.IsConvexObjective (strictHardFamily eps x0 H) := by sorry
