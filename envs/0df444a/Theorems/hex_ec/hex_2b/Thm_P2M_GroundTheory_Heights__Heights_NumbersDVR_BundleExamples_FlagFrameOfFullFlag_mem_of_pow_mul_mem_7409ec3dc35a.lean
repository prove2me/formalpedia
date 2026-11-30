-- Prove2me | Theorems.hex_ec.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_mem_of_pow_mul_mem_7409ec3dc35a
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_mem_of_pow_mul_mem_7409ec3dc35a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:06.626206+00:00
-- url     : https://prove2.me/theorems/ec2bdc89-24c6-5dd8-a436-dec72089fd65
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag mem of pow mul mem 7409ec3dc35a: P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of F
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag mem of pow mul mem 7409ec3dc35a construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag mem of pow mul mem 7409ec3dc35a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFrameOfFullFlag.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFrameOfFullFlag.lean#L50-L70

import Mathlib
import Definitions.hex_1a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisMore
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_mem_of_pow_mul_mem_7409ec3dc35a {F Ω : Type*} [CommRing F] [Field Ω] [Algebra F Ω] (S : Subalgebra F Ω)
    {k : ℕ} (f c : Fin k → Ω) (hf : ∀ l, f l ∈ S) (hc : ∀ l, c l ∈ S) (hsum : ∑ l, c l * f l = 1)
    (a : Ω) (ha : ∀ l, ∃ n : ℕ, f l ^ n * a ∈ S) : a ∈ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BundleExamples».«FlagFrameOfFullFlag».«mem_of_pow_mul_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_mem_of_pow_mul_mem_7409ec3dc35a
