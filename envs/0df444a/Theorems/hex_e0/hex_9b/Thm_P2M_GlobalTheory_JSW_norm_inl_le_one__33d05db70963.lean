-- Prove2me | Theorems.hex_e0.hex_9b.Thm_P2M_GlobalTheory_JSW_norm_inl_le_one__33d05db70963
-- name    : P2M_GlobalTheory_JSW_norm_inl_le_one__33d05db70963
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:20.350581+00:00
-- url     : https://prove2.me/theorems/e09bd7f9-ddcf-52b2-89f0-4c7a3b3fb727
-- title:
--   P2 M Global Theory JSW norm inl le one  33d05db70963: P2 M Global Theory JSW norm inl le one  33d05db70963
-- statement:
--   The P2 M Global Theory JSW norm inl le one  33d05db70963 construction uses the P2 M Global Theory JSW norm inl le one  33d05db70963 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKerOpRowFreqColGL.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKerOpRowFreqColGL.lean#L54-L56

import Mathlib
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW

theorem P2M_GlobalTheory_JSW_norm_inl_le_one__33d05db70963 (Z V : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ‖ContinuousLinearMap.inl ℝ Z V‖ ≤ 1 := by sorry

alias «GlobalTheory».«JSW».«norm_inl_le_one'» := P2M_GlobalTheory_JSW_norm_inl_le_one__33d05db70963
