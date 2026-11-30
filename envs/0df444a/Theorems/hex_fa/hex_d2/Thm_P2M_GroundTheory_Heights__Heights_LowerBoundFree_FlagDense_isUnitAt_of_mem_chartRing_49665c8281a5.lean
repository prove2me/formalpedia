-- Prove2me | Theorems.hex_fa.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isUnitAt_of_mem_chartRing_49665c8281a5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isUnitAt_of_mem_chartRing_49665c8281a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:30.092311+00:00
-- url     : https://prove2.me/theorems/fad25770-4746-519e-89b5-c69b16d7bd38
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Unit At of mem chart Ring 49665c8281a5: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Unit At of mem chart Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Unit At of mem chart Ring 49665c8281a5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Unit At of mem chart Ring 49665c8281a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L41-L45

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isUnitAt_of_mem_chartRing_49665c8281a5 (hgen : ∀ f : MRing ι, eval z (map (Int.castRingHom ℂ) f) = 0 → f ∈ mCoordIdeal y)
    {c : (k : K) → ι k} (hyc : segreCoord y c ≠ 0) (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) {r : Ω}
    (hr : r ∈ chartRing ℤ (segreCoord y) c) (hr0 : r ≠ 0) : IsUnitAt y r z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagDense».«isUnitAt_of_mem_chartRing» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isUnitAt_of_mem_chartRing_49665c8281a5
