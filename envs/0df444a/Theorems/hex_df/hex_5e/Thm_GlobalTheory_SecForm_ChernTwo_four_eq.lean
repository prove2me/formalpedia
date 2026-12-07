-- Prove2me | Theorems.hex_df.hex_5e.Thm_GlobalTheory_SecForm_ChernTwo_four_eq
-- name    : GlobalTheory.SecForm.ChernTwo.four_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:22.275984+00:00
-- url     : https://prove2.me/theorems/df5ee75e-2daf-5bf0-844e-02220f7660da
-- title:
--   Chern Two: four eq
-- statement:
--   The Chern Two construction uses the four eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L34-L36

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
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

theorem GlobalTheory.SecForm.ChernTwo.four_eq (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    four f = ∑ x : (Fin n × Fin n) × (Fin n × Fin n), f x.1.1 x.1.2 x.2.1 x.2.2 • (sym x.1 * sym x.2) := by sorry
