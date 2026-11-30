-- Prove2me | Theorems.hex_fe.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_continuousAt_72410ad4715f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_continuousAt_72410ad4715f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:41:22.612628+00:00
-- url     : https://prove2.me/theorems/feec4617-9fc0-4812-8ae5-1551d2e47174
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free holo On continuous At 72410ad4715f: P2 M Ground Theory Heights  Heights Lower Bound Free holo On continuous At 72410ad4715f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free holo On continuous At 72410ad4715f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free holo On continuous At 72410ad4715f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L205-L213

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_continuousAt_72410ad4715f {e : ℕ} {Y : Type} [TopologicalSpace Y] {A : FinHolAtlas e Y} {U : Set Y}
    {g : Y → ℂ} (hg : A.HoloOn U g) {x : Y} (hx : x ∈ U) : ContinuousAt g x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«holoOn_continuousAt» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_continuousAt_72410ad4715f
