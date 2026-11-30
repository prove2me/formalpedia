-- Prove2me | Theorems.hex_e0.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:34.956939+00:00
-- url     : https://prove2.me/theorems/e04dce52-ae48-44ea-870a-240a746a0650
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On congr open 2dadd8314720: P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On congr open 2dadd8314720
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On congr open 2dadd8314720 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On congr open 2dadd8314720 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L64-L77

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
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
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720 {F G : ℝ → E → ℝ} {f : E → ℝ} {L U : Set E} (hU : IsOpen U)
    (hLU : L ⊆ U) (hFG : ∀ᶠ t in 𝓝[>] 0, ∀ y ∈ U, F t y = G t y) (h : TendstoC2On G f L) :
    TendstoC2On F f L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TendstoC2On».«congr_open» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720
