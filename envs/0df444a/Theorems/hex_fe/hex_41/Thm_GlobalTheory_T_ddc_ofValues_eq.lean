-- Prove2me | Theorems.hex_fe.hex_41.Thm_GlobalTheory_T_ddc_ofValues_eq
-- name    : GlobalTheory.T.ddc_ofValues_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:23:12.642272+00:00
-- url     : https://prove2.me/theorems/fe41d91b-0ae4-5ba3-bc15-5afd0f0eb7b1
-- title:
--   T: ddc of Values eq
-- statement:
--   The T construction uses the ddc of Values eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEqStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEqStatement.lean#L11-L12

import Mathlib
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_76.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ddc_ofValues_eq : ∀ {n : ℕ} (α : V n → V n → V n → ℂ) (v : V n), (∀ a b, ContDiffAt ℝ 2 (fun x => α x (coordVec a) (coordVec b)) v) → kappa • delAt (dbarAt fun x => (ofValues (α x) : Alt n)) v = (ofValuesTwo (ddcForm α v) : Alt n) := by sorry
