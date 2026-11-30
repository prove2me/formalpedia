-- Prove2me | Theorems.hex_e4.hex_04.Thm_V7_Stage1E03_evaluateChecks_error_last
-- name    : V7.Stage1E03.evaluateChecks_error_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:20:44.904228+00:00
-- url     : https://prove2.me/theorems/e40485c1-982c-4b32-a3a2-fa582028e18c
-- title:
--   Stage1 E03: evaluate Checks error last
-- statement:
--   The Stage1 E03 construction uses the evaluate Checks error last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L125-L129
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L125-L129

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.evaluateChecks_error_last (p M : ℝ)
    {checks prior : List (ObservableGuardCheck d)} {failed} :
    evaluateChecks p M checks = .error (prior, failed) →
      prior.getLast? = some failed := by sorry
