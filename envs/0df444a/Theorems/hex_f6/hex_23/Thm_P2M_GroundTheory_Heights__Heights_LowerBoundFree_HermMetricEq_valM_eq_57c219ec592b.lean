-- Prove2me | Theorems.hex_f6.hex_23.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_valM_eq_57c219ec592b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_valM_eq_57c219ec592b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:08.358506+00:00
-- url     : https://prove2.me/theorems/f623e092-b6b9-5278-a601-80f5abf8e77f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq val M eq 57c219ec592b: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq val M eq 57c219ec592b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq val M eq 57c219ec592b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq val M eq 57c219ec592b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L147-L151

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
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_valM_eq_57c219ec592b (hz : z ∈ mcPts (mCoordIdeal y)) {S : Matrix (Fin N) (Fin N) Ω}
    {Sz : Matrix (Fin N) (Fin N) ℂ} (hS : ∀ p q, IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt y (S p q) z (Sz p q)) :
    valM y S z = Sz := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«valM_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_valM_eq_57c219ec592b
