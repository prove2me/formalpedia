-- Prove2me | Theorems.hex_df.hex_33.Thm_GlobalTheory_T_exists_affine_nbhd_preimage_le_of_closed_cover
-- name    : GlobalTheory.T.exists_affine_nbhd_preimage_le_of_closed_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:30.058027+00:00
-- url     : https://prove2.me/theorems/df3390d5-f1d6-4aa7-a12b-1f1d985f0a13
-- title:
--   T: exists affine nbhd preimage le of closed cover
-- statement:
--   The T construction uses the exists affine nbhd preimage le of closed cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedCoverAffineNbhdMapsIntoAffineStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedCoverAffineNbhdMapsIntoAffineStatement.lean#L6-L7

import Mathlib
import Definitions.hex_70.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedCoverAffineNbhdMapsIntoAffine
import Mathlib
import Definitions.hex_f6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedCoverAffineNbhdMapsIntoAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_affine_nbhd_preimage_le_of_closed_cover : ∀ (Y Y₁ Y₂ X : Scheme.{0}) (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y) [IsClosedImmersion j₁] [IsClosedImmersion j₂] (a₁ : Y₁ ⟶ X) (a₂ : Y₂ ⟶ X), (∀ y : Y, (∃ y₁, j₁ y₁ = y) ∨ ∃ y₂, j₂ y₂ = y) → (∀ (y₁ : Y₁) (y₂ : Y₂), j₁ y₁ = j₂ y₂ → a₁ y₁ = a₂ y₂) → ∀ y : Y, ∃ (W : Y.Opens) (U : X.affineOpens), IsAffineOpen W ∧ y ∈ W ∧ j₁ ⁻¹ᵁ W ≤ a₁ ⁻¹ᵁ U.1 ∧ j₂ ⁻¹ᵁ W ≤ a₂ ⁻¹ᵁ U.1 := by sorry
