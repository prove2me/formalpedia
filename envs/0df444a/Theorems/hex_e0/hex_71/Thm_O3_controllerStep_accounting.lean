-- Prove2me | Theorems.hex_e0.hex_71.Thm_O3_controllerStep_accounting
-- name    : O3.controllerStep_accounting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:08.827047+00:00
-- url     : https://prove2.me/theorems/e0715f59-f7c6-59d7-b482-3689bf9b4d35
-- title:
--   O3: controller Step accounting
-- statement:
--   The O3 construction uses the controller Step accounting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L145-L156
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L145-L156

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.controllerStep_accounting
    {cfg : ControllerConfig} {state : ControllerState d}
    (hstate : state.Accounting cfg) (report : TrialReport d) :
    match controllerStep cfg state report with
    | .next state' => state'.Accounting cfg
    | .done finish => finish.Accounting cfg := by sorry
