-- Prove2me | Theorems.hex_f7.hex_5f.Thm_GlobalTheory_finiteDimensional_fixedField_map_of_finiteIndex
-- name    : GlobalTheory.finiteDimensional_fixedField_map_of_finiteIndex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:30.98852+00:00
-- url     : https://prove2.me/theorems/f75f7ae6-28cb-40b6-bca6-6f81277030b6
-- title:
--   Global Theory: finite Dimensional fixed Field map of finite Index
-- statement:
--   The Global Theory construction uses the finite Dimensional fixed Field map of finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalFixedFieldMapOfFiniteIndex.lean#L77-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalFixedFieldMapOfFiniteIndex.lean#L77-L125

import Mathlib
import Definitions.hex_10.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField
open GlobalTheory

theorem GlobalTheory.finiteDimensional_fixedField_map_of_finiteIndex : ∀ {F E : Type} [Field F] [Field E]
    [Algebra F E] (G : Type) [Group G] (act : G →* (E ≃ₐ[F] E)) (N : Subgroup G), N.FiniteIndex →
    (∀ x : E, (∀ g, act g x = x) → x ∈ (⊥ : IntermediateField F E)) →
    FiniteDimensional F (IntermediateField.fixedField (N.map act)) := by sorry
