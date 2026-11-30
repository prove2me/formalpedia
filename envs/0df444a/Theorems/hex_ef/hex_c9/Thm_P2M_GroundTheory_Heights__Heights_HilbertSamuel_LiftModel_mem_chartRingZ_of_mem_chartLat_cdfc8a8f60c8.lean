-- Prove2me | Theorems.hex_ef.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_mem_chartRingZ_of_mem_chartLat_cdfc8a8f60c8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_mem_chartRingZ_of_mem_chartLat_cdfc8a8f60c8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:04:08.734006+00:00
-- url     : https://prove2.me/theorems/efc9cffb-5110-5ab9-87d4-363c439689eb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model mem chart Ring Z of mem chart Lat cdfc8a8f60c8: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model mem chart Ring Z of mem char
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model mem chart Ring Z of mem chart Lat cdfc8a8f60c8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model mem chart Ring Z of mem chart Lat cdfc8a8f60c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L29-L33

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_mem_chartRingZ_of_mem_chartLat_cdfc8a8f60c8 {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {n : K → ℤ} {x : Ω} (hx : x ∈ chartLat y n 1) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : x * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«mem_chartRingZ_of_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_mem_chartRingZ_of_mem_chartLat_cdfc8a8f60c8
