-- Prove2me | Theorems.hex_fa.hex_42.Thm_V7_Stage4AboveTwoFinalTrial_total_chain
-- name    : V7.Stage4AboveTwoFinalTrial.total_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:55:23.361434+00:00
-- url     : https://prove2.me/theorems/fa429698-3bf9-5ac6-809d-d594da7499ee
-- title:
--   Stage4 Above Two Final Trial: total chain
-- statement:
--   The Stage4 Above Two Final Trial construction uses the total chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Ledger.lean#L48-L56
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Ledger.lean#L48-L56

import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Definitions.hex_45.hex_1f.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Ledger
import Theorems.hex_7e.hex_9a.Thm_V7_Stage3BelowTwoS3F_total_chain

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F

theorem V7.Stage4AboveTwoFinalTrial.total_chain (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m₂ : ℕ) :
    chainChecks (phaseOneObs p eps M D x0 oracle 0)
      (phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
        phaseTwoNewTrace p eps M D x0 oracle m₂) =
      allChecks p eps M D x0 oracle (nF p eps M D) m₂ := by sorry
