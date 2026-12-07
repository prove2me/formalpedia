-- Prove2me | Theorems.hex_f9.hex_d7.Thm_GlobalTheory_SecForm_coordVec_expand
-- name    : GlobalTheory.SecForm.coordVec_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:11.796187+00:00
-- url     : https://prove2.me/theorems/f9d792fa-ad4f-52d4-8a12-b4a3f23b8237
-- title:
--   Sec Form: coord Vec expand
-- statement:
--   The Sec Form construction uses the coord Vec expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullOfValuesSesq.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullOfValuesSesq.lean#L13-L15

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOfValuesSesq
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
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.SecForm

theorem GlobalTheory.SecForm.coordVec_expand {n : ℕ} (w : V n) : w = ∑ a, w a • coordVec a := by sorry
