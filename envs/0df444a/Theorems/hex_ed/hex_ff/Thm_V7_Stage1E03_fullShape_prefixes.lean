-- Prove2me | Theorems.hex_ed.hex_ff.Thm_V7_Stage1E03_fullShape_prefixes
-- name    : V7.Stage1E03.fullShape_prefixes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:19:26.444424+00:00
-- url     : https://prove2.me/theorems/edffd1a3-c22f-599e-96d3-8be58882ecf7
-- title:
--   Stage1 E03: full Shape prefixes
-- statement:
--   The Stage1 E03 construction uses the full Shape prefixes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L290-L309
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L290-L309

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.fullShape_prefixes {inst : PositiveInstance 2 d x0}
    {eps M : ℝ} {n : ℕ} {report : TrialReport d}
    (hshape : FullReportShape inst eps M n report) :
    report.trace <+: sourcePlannedTrace inst M n ∧
    report.checkedGuards <+: sourceGuardSchedule inst M n := by sorry
