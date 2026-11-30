-- Prove2me | Theorems.hex_dd.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_chernForm_isLinearMap_beaaf12bd46b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_chernForm_isLinearMap_beaaf12bd46b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:08.635877+00:00
-- url     : https://prove2.me/theorems/ddc59201-c1e6-404a-b119-fc4546a548c3
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Family chern Form is Linear Map beaaf12bd46b: P2 M Ground Theory Heights  Heights Analytic Limit Family chern Form is Linear Map beaaf12bd46b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Family chern Form is Linear Map beaaf12bd46b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Family chern Form is Linear Map beaaf12bd46b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean#L35-L47

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_chernForm_isLinearMap_beaaf12bd46b (F : Family A) {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ]
    (c : Λ →ₗ[ℝ] (Fin F.m → ℝ)) (t : ℝ) (x y : X) :
    IsLinearMap ℝ fun lam => (F.chernForm (c lam) t).φ x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«Family».«chernForm_isLinearMap» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_chernForm_isLinearMap_beaaf12bd46b
