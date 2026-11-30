-- Prove2me | Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
-- name    : V7.Stage1E03.phaseABudget_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:07:13.253659+00:00
-- url     : https://prove2.me/theorems/ede680f8-2661-5d1b-be6c-7264b0a1df97
-- title:
--   Stage1 E03: phase ABudget eq
-- statement:
--   The Stage1 E03 construction uses the phase ABudget eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/SourceData.lean#L201-L207
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/SourceData.lean#L201-L207

import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
set_option autoImplicit true
open scoped BigOperators
open V7
open V7.Stage1E03

theorem V7.Stage1E03.phaseABudget_eq (n fuel : ℕ) :
    phaseABudget n fuel = 2 * fuel + n + 1 := by sorry
