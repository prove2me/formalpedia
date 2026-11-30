-- Prove2me | Theorems.hex_fc.hex_fb.Thm_V7_Stage6StrictDeterministic_hardSlope_lipschitz
-- name    : V7.Stage6StrictDeterministic.hardSlope_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:32:08.29397+00:00
-- url     : https://prove2.me/theorems/fcfb18da-c071-5ab7-aef0-bc5e84f8b15d
-- title:
--   Stage6 Strict Deterministic: hard Slope lipschitz
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Slope lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L283-L302
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L283-L302

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardSlope_lipschitz {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H)
    (x y : ℝ) :
    |hardSlope eps H x - hardSlope eps H y| ≤
      ((2 * eps) / H) * |x - y| := by sorry
