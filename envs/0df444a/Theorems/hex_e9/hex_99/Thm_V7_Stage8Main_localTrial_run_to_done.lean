-- Prove2me | Theorems.hex_e9.hex_99.Thm_V7_Stage8Main_localTrial_run_to_done
-- name    : V7.Stage8Main.localTrial_run_to_done
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:31.02138+00:00
-- url     : https://prove2.me/theorems/e9999582-ae3a-4123-bd04-c9b6447e3796
-- title:
--   Stage8 Main: local Trial run to done
-- statement:
--   The Stage8 Main construction uses the local Trial run to done property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L38-L88
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L38-L88

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.localTrial_run_to_done (oracle : PairOracle d)
    (data : RuntimeData d) (state : RuntimeControllerState d)
    (pre : List (Observation d)) :
    ∀ {localFuel : ℕ} {machineState : (runtimeTrial data state).State}
      {localHistory : List (Observation d)} {report : TrialReport d}
      {finish : RuntimeFinish d},
      (runtimeTrial data state).runFuel oracle localFuel machineState localHistory =
        some report →
      controllerStep data state report = .success finish →
      ∃ methodFuel,
        (currentMethod d).runFuel oracle methodFuel
          (.localTrial data state machineState localHistory)
          (pre ++ localHistory) =
        some (⟨finish.returned, pre ++ report.trace⟩ : O3.RunResult d) := by sorry
