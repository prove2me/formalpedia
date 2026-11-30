-- Prove2me | Theorems.hex_e1.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_leviForm_comp_clm_c7e83918b0c5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_leviForm_comp_clm_c7e83918b0c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:24.644778+00:00
-- url     : https://prove2.me/theorems/e17ec8d8-b9e3-5233-b55f-d9d9072867d9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics levi Form comp clm c7e83918b0c5: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics levi Form comp clm c7e839
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics levi Form comp clm c7e83918b0c5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics levi Form comp clm c7e83918b0c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L15-L35

import Mathlib
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_dd.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageMetrics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageMetrics

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_leviForm_comp_clm_c7e83918b0c5 {E F : Type} [Fintype E] [Fintype F] (L : (E → ℂ) →L[ℂ] (F → ℂ))
    {φ : (F → ℂ) → ℝ} {z : E → ℂ} (hφ : ContDiffAt ℝ 2 φ (L z)) (w : E → ℂ) :
    leviForm (fun y => φ (L y)) z w = leviForm φ (L z) (L w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageMetrics».«leviForm_comp_clm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_leviForm_comp_clm_c7e83918b0c5
