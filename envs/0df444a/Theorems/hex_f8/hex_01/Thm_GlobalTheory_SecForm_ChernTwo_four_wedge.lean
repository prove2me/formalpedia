-- Prove2me | Theorems.hex_f8.hex_01.Thm_GlobalTheory_SecForm_ChernTwo_four_wedge
-- name    : GlobalTheory.SecForm.ChernTwo.four_wedge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:21:10.361483+00:00
-- url     : https://prove2.me/theorems/f8018c86-0eb0-58c2-a6d0-84d6de2c39c3
-- title:
--   Chern Two: four wedge
-- statement:
--   The Chern Two construction uses the four wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L63-L78

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.ChernTwo
variable {n : ℕ}

theorem GlobalTheory.SecForm.ChernTwo.four_wedge (α β : V n → V n → ℂ) :
    four (fun a b c d => wedge α β (coordVec a) (coordVec b) (coordVec c) (coordVec d)) =
      (4 : ℂ) • (ofValues α * ofValues β) := by sorry
