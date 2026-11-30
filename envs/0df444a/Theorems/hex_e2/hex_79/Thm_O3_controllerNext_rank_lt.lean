-- Prove2me | Theorems.hex_e2.hex_79.Thm_O3_controllerNext_rank_lt
-- name    : O3.controllerNext_rank_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:45.007333+00:00
-- url     : https://prove2.me/theorems/e2790b5c-c8a8-4b35-88e4-0a9af91cc8db
-- title:
--   O3: controller Next rank lt
-- statement:
--   The O3 construction uses the controller Next rank lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L274-L319
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L274-L319

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.controllerNext_rank_lt
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (caps : ControllerCaps cfg L R)
    {state state' : ControllerState d}
    (hs : state.scaleEpoch ≤ caps.scaleCap)
    (hj : state.radiusLevel ≤ caps.radiusCap)
    (hvalid : TrialValid oracle gradientSize cfg.eps L R
      (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state))
    (hnext : ControllerNext routine cfg state' state) :
    controllerRank caps state' < controllerRank caps state := by sorry
