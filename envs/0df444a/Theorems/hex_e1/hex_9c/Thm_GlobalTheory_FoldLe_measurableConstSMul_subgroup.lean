-- Prove2me | Theorems.hex_e1.hex_9c.Thm_GlobalTheory_FoldLe_measurableConstSMul_subgroup
-- name    : GlobalTheory.FoldLe.measurableConstSMul_subgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:56:56.321304+00:00
-- url     : https://prove2.me/theorems/e19c7729-f3e5-4db0-a4b0-350cbf4d1b25
-- title:
--   Fold Le: measurable Const SMul subgroup
-- statement:
--   The Fold Le construction uses the measurable Const SMul subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L46-L48

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe

theorem GlobalTheory.FoldLe.measurableConstSMul_subgroup {X : Type} [Group X] [MeasurableSpace X] (H : Subgroup X)
    (hmul : ∀ g : X, Measurable (g * ·)) : MeasurableConstSMul H X := by sorry
