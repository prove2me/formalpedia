-- Prove2me | Theorems.hex_f8.hex_8f.Thm_FairSelling_ChargeTPS_CStage_toStage_served
-- name    : FairSelling.ChargeTPS.CStage.toStage_served
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:16:17.50113+00:00
-- url     : https://prove2.me/theorems/f88f739c-6d3b-4c1f-a69d-950bc956348c
-- title:
--   CStage: to Stage served
-- statement:
--   The CStage construction uses the to Stage served property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxCharge.lean#L270-L270
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxCharge.lean#L270-L270

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
import Definitions.hex_9f.hex_50.Def_RequestProject_TPSSefxCharge
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.ChargeTPS.CStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
omit [Fintype G]

theorem FairSelling.ChargeTPS.CStage.toStage_served (s : CStage G n) : (s.toStage).served = s.served := by sorry

attribute [defeq] FairSelling.ChargeTPS.CStage.toStage_served
