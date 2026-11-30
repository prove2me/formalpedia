-- Prove2me | Theorems.hex_f0.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_smul_4180ad8c7c6a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_smul_4180ad8c7c6a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:58.596178+00:00
-- url     : https://prove2.me/theorems/f0275aa0-9abc-4b2b-8e54-6f25d93fcaab
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section smul 4180ad8c7c6a: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section smul 4180ad8c7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section smul 4180ad8c7c6a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section smul 4180ad8c7c6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L162-L167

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_smul_4180ad8c7c6a {W : ChartBundle ℤ (segreCoord y) N E} {e : E} (s : K → ℂ)
    (hs : ∀ k, s k ≠ 0) {z' : (Σ k, ι k) → ℂ} (hz' : z' = fun p => s p.1 * z p)
    (he : IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W z e) : IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W z' e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«isLocSection_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_smul_4180ad8c7c6a
