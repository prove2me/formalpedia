-- Prove2me | Theorems.hex_f5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_pow_495ef5a0cdf7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_pow_495ef5a0cdf7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:48.557852+00:00
-- url     : https://prove2.me/theorems/f501d956-dff5-513a-adef-a1cf3bac0df4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At pow 495ef5a0cdf7: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At pow 495ef5a0cdf7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At pow 495ef5a0cdf7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At pow 495ef5a0cdf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L39-L47

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_pow_495ef5a0cdf7 {a : Ω} (ha : IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y a z) (n : ℕ) :
    IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y (a ^ n) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«regularAt_pow» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_pow_495ef5a0cdf7
