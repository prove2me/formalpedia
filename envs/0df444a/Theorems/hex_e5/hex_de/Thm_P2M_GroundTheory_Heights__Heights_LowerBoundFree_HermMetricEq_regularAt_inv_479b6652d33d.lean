-- Prove2me | Theorems.hex_e5.hex_de.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_inv_479b6652d33d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_inv_479b6652d33d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:41.373129+00:00
-- url     : https://prove2.me/theorems/e5dedc47-2720-59b2-be3d-5cbe27989956
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At inv 479b6652d33d: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At inv 479b6652d33d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At inv 479b6652d33d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq regular At inv 479b6652d33d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L25-L37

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_inv_479b6652d33d {f : Ω} (hf0 : f ≠ 0) (hf : IsUnitAt y f z) :
    IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y f⁻¹ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«regularAt_inv» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_inv_479b6652d33d
