-- Prove2me | Theorems.hex_ea.hex_dc.Thm_GlobalTheory_SecForm_ofValues_mul_ofValues
-- name    : GlobalTheory.SecForm.ofValues_mul_ofValues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:21:25.217078+00:00
-- url     : https://prove2.me/theorems/eadcf30f-13ee-5fc4-bad4-b07ec3d8b18e
-- title:
--   Sec Form: of Values mul of Values
-- statement:
--   The Sec Form construction uses the of Values mul of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValues.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValues.lean#L77-L80

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm

theorem GlobalTheory.SecForm.ofValues_mul_ofValues {n : ℕ} (α β : V n → V n → ℂ) :
    ofValues α * ofValues β = ofValuesTwo (wedge α β) := by sorry
