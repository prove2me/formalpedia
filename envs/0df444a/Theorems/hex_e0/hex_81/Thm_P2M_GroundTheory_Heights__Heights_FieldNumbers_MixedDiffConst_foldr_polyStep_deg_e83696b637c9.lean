-- Prove2me | Theorems.hex_e0.hex_81.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_foldr_polyStep_deg_e83696b637c9
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_foldr_polyStep_deg_e83696b637c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:16:58.893598+00:00
-- url     : https://prove2.me/theorems/e081e7f4-853f-40f8-819a-023e2f48cbd7
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers Mixed Diff Const foldr poly Step deg e83696b637c9: P2 M Ground Theory Heights  Heights Field Numbers Mixed Diff Const foldr poly Step deg e83696b637c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers Mixed Diff Const foldr poly Step deg e83696b637c9 construction uses the P2 M Ground Theory Heights  Heights Field Numbers Mixed Diff Const foldr poly Step deg e83696b637c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PMixedDiffConst.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PMixedDiffConst.lean#L106-L116

import Mathlib
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_65.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMixedDiffConst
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
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR Filter
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.FieldNumbers.MixedDiffConst
variable {K : Type}

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_foldr_polyStep_deg_e83696b637c9 (L : List (K → ℤ)) (p : MvPolynomial K ℚ) :
    L.foldr polyStep p = 0 ∨ (L.foldr polyStep p).totalDegree + L.length ≤ p.totalDegree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«MixedDiffConst».«foldr_polyStep_deg» := P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_foldr_polyStep_deg_e83696b637c9
