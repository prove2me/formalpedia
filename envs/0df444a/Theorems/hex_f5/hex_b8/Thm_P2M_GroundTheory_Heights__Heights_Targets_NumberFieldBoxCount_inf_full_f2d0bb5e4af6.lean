-- Prove2me | Theorems.hex_f5.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_inf_full_f2d0bb5e4af6
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_inf_full_f2d0bb5e4af6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:15.367525+00:00
-- url     : https://prove2.me/theorems/f5b88e6c-fdf7-4193-8b82-9e6387819168
-- title:
--   P2 M Ground Theory Heights  Heights Targets Number Field Box Count inf full f2d0bb5e4af6: P2 M Ground Theory Heights  Heights Targets Number Field Box Count inf full f2d0bb5e4af6
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Number Field Box Count inf full f2d0bb5e4af6 construction uses the P2 M Ground Theory Heights  Heights Targets Number Field Box Count inf full f2d0bb5e4af6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L15-L27

import Mathlib
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
import Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_1a.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNumberFieldBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount

theorem P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_inf_full_f2d0bb5e4af6 {F : Type*} [Field F] {L B : AddSubgroup F}
    (hL : ∀ x : F, ∃ n : ℕ, 0 < n ∧ (n : F) * x ∈ L) (hB : ∀ x : F, ∃ n : ℕ, 0 < n ∧ (n : F) * x ∈ B) :
    ∀ x : F, ∃ n : ℕ, 0 < n ∧ (n : F) * x ∈ L ⊓ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NumberFieldBoxCount».«inf_full» := P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_inf_full_f2d0bb5e4af6
