-- Prove2me | Theorems.hex_e3.hex_ad.Thm_QseriesFormalization_Ch10_PhiInt_norm_neg
-- name    : QseriesFormalization.Ch10.PhiInt.norm_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:44:53.576616+00:00
-- url     : https://prove2.me/theorems/e3ad2c25-5b8e-42a4-8ec1-b79fdb7fbbb3
-- title:
--   Phi Int: norm neg
-- statement:
--   The Phi Int construction uses the norm neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L51-L52
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L51-L52

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.norm_neg (x : PhiInt) : norm (-x) = norm x := by sorry
