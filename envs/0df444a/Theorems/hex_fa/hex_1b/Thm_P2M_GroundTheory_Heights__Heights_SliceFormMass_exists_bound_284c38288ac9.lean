-- Prove2me | Theorems.hex_fa.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SliceFormMass_exists_bound_284c38288ac9
-- name    : P2M_GroundTheory_Heights__Heights_SliceFormMass_exists_bound_284c38288ac9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:26.781304+00:00
-- url     : https://prove2.me/theorems/fa1bf1d5-3fd8-5173-b721-cd8a83daa0b4
-- title:
--   P2 M Ground Theory Heights  Heights Slice Form Mass exists bound 284c38288ac9: P2 M Ground Theory Heights  Heights Slice Form Mass exists bound 284c38288ac9
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Form Mass exists bound 284c38288ac9 construction uses the P2 M Ground Theory Heights  Heights Slice Form Mass exists bound 284c38288ac9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormMass.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormMass.lean#L18-L32

import Mathlib
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_2c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
open GroundTheory.Heights₂.Heights.SliceFormMass

theorem P2M_GroundTheory_Heights__Heights_SliceFormMass_exists_bound_284c38288ac9 {n : ℕ} (f : (Fin n → ℂ) → ℝ)
    (hf0 : ∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → f (t • x) = f x) (hfc : ContinuousOn f {x | x ≠ 0}) :
    ∃ M : ℝ, ∀ x : Fin n → ℂ, x ≠ 0 → |f x| ≤ M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceFormMass».«exists_bound» := P2M_GroundTheory_Heights__Heights_SliceFormMass_exists_bound_284c38288ac9
