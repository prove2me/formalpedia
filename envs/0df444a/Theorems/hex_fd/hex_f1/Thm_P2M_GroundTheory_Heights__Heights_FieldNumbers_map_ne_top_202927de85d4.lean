-- Prove2me | Theorems.hex_fd.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_map_ne_top_202927de85d4
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_map_ne_top_202927de85d4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:17:56.474207+00:00
-- url     : https://prove2.me/theorems/fdf143b3-f2bf-4e84-8ac4-1fd7f33a4b0c
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers map ne top 202927de85d4: P2 M Ground Theory Heights  Heights Field Numbers map ne top 202927de85d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers map ne top 202927de85d4 construction uses the P2 M Ground Theory Heights  Heights Field Numbers map ne top 202927de85d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PIntNumBaseChange.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PIntNumBaseChange.lean#L102-L109

import Mathlib
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_3d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PGradedFinite
import Definitions.hex_43.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {σ : Type*} {F : Type*} [Field F] {F' : Type*} [Field F'] [Algebra F F']

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_map_ne_top_202927de85d4 {I : Ideal (MvPolynomial σ F)} (hI : I ≠ ⊤) :
    I.map (map (algebraMap F F')) ≠ ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«map_ne_top» := P2M_GroundTheory_Heights__Heights_FieldNumbers_map_ne_top_202927de85d4
