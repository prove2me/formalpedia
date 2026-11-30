-- Prove2me | Theorems.hex_e2.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_pow_mem_pow_mul_e7c76fc03cc4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_pow_mem_pow_mul_e7c76fc03cc4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:15.17887+00:00
-- url     : https://prove2.me/theorems/e2028eaf-b608-573b-b6fc-7da63489fbdf
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens pow mem pow mul e7c76fc03cc4: P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens po
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens pow mem pow mul e7c76fc03cc4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens pow mem pow mul e7c76fc03cc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L170-L172

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)
variable {I}
omit [IsLocalRing A]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_pow_mem_pow_mul_e7c76fc03cc4 {d : ℕ} {x : A} (hx : x ∈ I ^ d) (k : ℕ) : x ^ k ∈ I ^ (d * k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PrincipalReductionOfBoundedGens».«pow_mem_pow_mul» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_pow_mem_pow_mul_e7c76fc03cc4
