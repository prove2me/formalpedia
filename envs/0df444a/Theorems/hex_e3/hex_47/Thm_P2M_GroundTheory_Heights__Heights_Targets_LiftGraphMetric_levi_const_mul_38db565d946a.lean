-- Prove2me | Theorems.hex_e3.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_levi_const_mul_38db565d946a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_levi_const_mul_38db565d946a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:29:29.531034+00:00
-- url     : https://prove2.me/theorems/e3474ea0-47f9-5266-b3fb-ea9389f505cb
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Metric levi const mul 38db565d946a: P2 M Ground Theory Heights  Heights Targets Lift Graph Metric levi const mul 38db565d946a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Metric levi const mul 38db565d946a construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Metric levi const mul 38db565d946a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean#L117-L125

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_levi_const_mul_38db565d946a {κ : Type} [Fintype κ] {g : (κ → ℂ) → ℝ} {z : κ → ℂ} (c : ℝ)
    (hg : ContDiffAt ℝ 2 g z) (w : κ → ℂ) :
    ReciprocityTheory.AnForm.levi (fun y => c * g y) z w = c * ReciprocityTheory.AnForm.levi g z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphMetric».«levi_const_mul» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_levi_const_mul_38db565d946a
