-- Prove2me | Theorems.hex_fc.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_log_h_068203dcfe61
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_log_h_068203dcfe61
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:05.034722+00:00
-- url     : https://prove2.me/theorems/fcb18451-5ab6-525e-96ef-2ffa0351c851
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff log h 068203dcfe61: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff log h 068203dcfe61
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff log h 068203dcfe61 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff log h 068203dcfe61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L27-L35

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_log_h_068203dcfe61 {A : HermLine (PBlk 2)} (hA : IsSmoothHerm A) {g : ℂ → (Σ k : Unit, PBlk 2 k) → ℂ}
    (hg : ContDiff ℝ 2 g) (hne : ∀ w, ∃ i, g w ⟨(), i⟩ ≠ 0) : ContDiff ℝ 2 fun w => Real.log (A.h (g w)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«contDiff_log_h» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_log_h_068203dcfe61
