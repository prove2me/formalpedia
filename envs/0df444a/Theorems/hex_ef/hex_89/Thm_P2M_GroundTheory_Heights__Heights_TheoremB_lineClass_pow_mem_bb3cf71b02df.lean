-- Prove2me | Theorems.hex_ef.hex_89.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_pow_mem_bb3cf71b02df
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_pow_mem_bb3cf71b02df
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:54:15.698798+00:00
-- url     : https://prove2.me/theorems/ef895059-dce3-4906-abd4-041982cd2dde
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B line Class pow mem bb3cf71b02df: P2 M Ground Theory Heights  Heights Theorem B line Class pow mem bb3cf71b02df
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B line Class pow mem bb3cf71b02df construction uses the P2 M Ground Theory Heights  Heights Theorem B line Class pow mem bb3cf71b02df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean#L20-L22

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)

theorem P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_pow_mem_bb3cf71b02df (u : Idx d → ℚ) : lineClass d u ^ (d.D + 1) ∈ topSpace d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«lineClass_pow_mem» := P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_pow_mem_bb3cf71b02df
