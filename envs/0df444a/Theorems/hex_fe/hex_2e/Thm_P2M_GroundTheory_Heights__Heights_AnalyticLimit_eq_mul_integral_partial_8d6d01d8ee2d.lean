-- Prove2me | Theorems.hex_fe.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_eq_mul_integral_partial_8d6d01d8ee2d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_eq_mul_integral_partial_8d6d01d8ee2d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:22.345297+00:00
-- url     : https://prove2.me/theorems/fe2e6a6a-6263-535d-bd5a-ef3286b9c96b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit eq mul integral partial 8d6d01d8ee2d: P2 M Ground Theory Heights  Heights Analytic Limit eq mul integral partial 8d6d01d8ee2d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit eq mul integral partial 8d6d01d8ee2d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit eq mul integral partial 8d6d01d8ee2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L77-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L77-L98

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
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
open Metric Set Filter Topology
open scoped Interval
noncomputable section
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_eq_mul_integral_partial_8d6d01d8ee2d {Ω : Set (Fin D → ℂ)} {F : (Fin D → ℂ) → ℂ} {i : Fin D}
    (hF : AnalyticOnNhd ℂ F Ω) (h0 : ∀ z ∈ Ω, z i = 0 → F z = 0) {p : Fin D → ℂ} {r : ℝ}
    (hp : p i = 0) (hball : ball p r ⊆ Ω) {z : Fin D → ℂ} (hz : z ∈ ball p r) :
    F z = z i * ∫ t in (0 : ℝ)..1, fderiv ℂ F (coordScale i t z) (Pi.single i 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«eq_mul_integral_partial» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_eq_mul_integral_partial_8d6d01d8ee2d
