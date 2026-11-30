-- Prove2me | Theorems.hex_f7.hex_c6.Thm_V7_Stage8Main_localTrial_run_to_next
-- name    : V7.Stage8Main.localTrial_run_to_next
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:42.599465+00:00
-- url     : https://prove2.me/theorems/f7c664bf-9882-5e1e-8678-0fbbc2a750fd
-- title:
--   Stage8 Main: local Trial run to next
-- statement:
--   The Stage8 Main construction uses the local Trial run to next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L90-L153
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L90-L153

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.localTrial_run_to_next (oracle : PairOracle d)
    (data : RuntimeData d) (state state' : RuntimeControllerState d)
    (pre : List (Observation d)) {result : O3.RunResult d} {tailFuel : ℕ} :
    ∀ {localFuel : ℕ} {machineState : (runtimeTrial data state).State}
      {localHistory : List (Observation d)} {report : TrialReport d},
      (runtimeTrial data state).runFuel oracle localFuel machineState localHistory =
        some report →
      controllerStep data state report = .exhausted state' →
      (currentMethod d).runFuel oracle tailFuel (.controllerReady data state')
        (pre ++ report.trace) = some result →
      ∃ methodFuel,
        (currentMethod d).runFuel oracle methodFuel
          (.localTrial data state machineState localHistory)
          (pre ++ localHistory) = some result := by sorry
