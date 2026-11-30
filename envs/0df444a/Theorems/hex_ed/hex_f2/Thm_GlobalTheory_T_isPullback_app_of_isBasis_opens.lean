-- Prove2me | Theorems.hex_ed.hex_f2.Thm_GlobalTheory_T_isPullback_app_of_isBasis_opens
-- name    : GlobalTheory.T.isPullback_app_of_isBasis_opens
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:20.719996+00:00
-- url     : https://prove2.me/theorems/edf2558b-1f55-4b83-aae8-3e9ae1319ed8
-- title:
--   T: is Pullback app of is Basis opens
-- statement:
--   The T construction uses the is Pullback app of is Basis opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackAppOfIsBasisOpensStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackAppOfIsBasisOpensStatement.lean#L6-L7

import Mathlib
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackAppOfIsBasisOpens
import Mathlib
import Definitions.hex_b7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackAppOfIsBasisOpensStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPullback_app_of_isBasis_opens : ∀ (Y₀ Y₁ Y₂ Y : Scheme.{0}) (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂) (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y) (hw : i₁ ≫ j₁ = i₂ ≫ j₂) (𝒱 : Set Y.Opens), TopologicalSpace.Opens.IsBasis 𝒱 → (∀ V ∈ 𝒱, IsPullback (j₁.app V) (j₂.app V) (i₁.appLE (j₁ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) le_rfl) (i₂.appLE (j₂ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) (by rw [hw]; exact le_rfl))) → ∀ V : Y.Opens, IsPullback (j₁.app V) (j₂.app V) (i₁.appLE (j₁ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) le_rfl) (i₂.appLE (j₂ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) (by rw [hw]; exact le_rfl)) := by sorry
