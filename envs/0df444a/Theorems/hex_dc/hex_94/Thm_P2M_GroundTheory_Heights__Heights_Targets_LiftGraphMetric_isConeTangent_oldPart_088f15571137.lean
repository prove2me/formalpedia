-- Prove2me | Theorems.hex_dc.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isConeTangent_oldPart_088f15571137
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isConeTangent_oldPart_088f15571137
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:42:09.866609+00:00
-- url     : https://prove2.me/theorems/dc946a75-9458-5053-a837-519a1fdc0510
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric is Cone Tangent old Part 088f15571137: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric is Cone Tangent old Part 088f15571137
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric is Cone Tangent old Part 088f15571137 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric is Cone Tangent old Part 088f15571137 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L90-L115

import Mathlib
import Definitions.hex_72.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphMetric
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isConeTangent_oldPart_088f15571137 {y : (Σ k, ι k) → Ω} {v : Fin r → Ω} {P0 : Ideal (MRing ι)}
    (hP0 : P0 ≤ mCoordIdeal y) {z ξ : (Σ k, addIdx ι r k) → ℂ}
    (hξ : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z ξ) :
    IsConeTangent (Int.castRingHom ℂ) P0 (basePart₂ z) (basePart₂ ξ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«isConeTangent_oldPart» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isConeTangent_oldPart_088f15571137
