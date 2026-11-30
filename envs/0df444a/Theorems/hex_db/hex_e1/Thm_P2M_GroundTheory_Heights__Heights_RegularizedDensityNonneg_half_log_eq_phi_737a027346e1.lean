-- Prove2me | Theorems.hex_db.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_RegularizedDensityNonneg_half_log_eq_phi_737a027346e1
-- name    : P2M_GroundTheory_Heights__Heights_RegularizedDensityNonneg_half_log_eq_phi_737a027346e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:11.484041+00:00
-- url     : https://prove2.me/theorems/dbe19b97-1121-532a-9e73-22392bd4f93a
-- title:
--   P2 M Ground Theory Heights  Heights Regularized Density Nonneg half log eq phi 737a027346e1: P2 M Ground Theory Heights  Heights Regularized Density Nonneg half log eq phi 737a027346e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Regularized Density Nonneg half log eq phi 737a027346e1 construction uses the P2 M Ground Theory Heights  Heights Regularized Density Nonneg half log eq phi 737a027346e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegDensNonneg.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegDensNonneg.lean#L22-L26

import Mathlib
import Definitions.hex_d6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegDensNonneg
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_19.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PGradDensSheetBound
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7a.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegDensNonneg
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
open Matrix ComplexSets
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.RegularizedDensityNonneg

theorem P2M_GroundTheory_Heights__Heights_RegularizedDensityNonneg_half_log_eq_phi_737a027346e1 (a : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log (‖a‖ ^ 2 + ε) / 2 = phi (![a, ((√ε : ℝ) : ℂ)] : Fin 2 → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegularizedDensityNonneg».«half_log_eq_phi» := P2M_GroundTheory_Heights__Heights_RegularizedDensityNonneg_half_log_eq_phi_737a027346e1
