-- Prove2me | Theorems.hex_e1.hex_e4.Thm_V7_Stage1E03_checkHolds_exact_iff
-- name    : V7.Stage1E03.checkHolds_exact_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:06:35.364613+00:00
-- url     : https://prove2.me/theorems/e1e4604b-3499-5e6d-b23c-a59ccb49b730
-- title:
--   Stage1 E03: check Holds exact iff
-- statement:
--   The Stage1 E03 construction uses the check Holds exact iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L6-L15
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L6-L15

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.checkHolds_exact_iff (p M : ℝ) (oracle : PairOracle d)
    (kind : ObservableGuardKind) (x y : Point d) :
    CheckHolds p M (exactGuardCheck kind oracle x y) ↔
      ¬ GuardFails p M oracle
        (exactGuardCheck kind oracle x y).failure := by sorry
