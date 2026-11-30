-- Prove2me | Theorems.hex_e4.hex_33.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_liePowerSum_isHomogeneous_acdde0b14511
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_liePowerSum_isHomogeneous_acdde0b14511
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:47.345302+00:00
-- url     : https://prove2.me/theorems/e433c154-0862-54d2-b529-df6425551bbe
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B lie Power Sum is Homogeneous acdde0b14511: P2 M Ground Theory Heights  Heights Theorem B lie Power Sum is Homogeneous acdde0b14511
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B lie Power Sum is Homogeneous acdde0b14511 construction uses the P2 M Ground Theory Heights  Heights Theorem B lie Power Sum is Homogeneous acdde0b14511 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPWellDefined.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPWellDefined.lean#L12-L19

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_6f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPWellDefined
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_liePowerSum_isHomogeneous_acdde0b14511 (d : IndexData) (m : ℕ) (e : Emb d) :
    (liePowerSum d m e).IsHomogeneous m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«liePowerSum_isHomogeneous» := P2M_GroundTheory_Heights__Heights_TheoremB_liePowerSum_isHomogeneous_acdde0b14511
