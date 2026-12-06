-- Prove2me | Theorems.hex_f8.hex_75.Thm_GlobalTheory_T_indefiniteUnitaryCharacter_eq_one_cayleyRotation
-- name    : GlobalTheory.T.indefiniteUnitaryCharacter_eq_one_cayleyRotation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:34:25.114196+00:00
-- url     : https://prove2.me/theorems/f87517fc-efb6-534a-bc09-6524860a6ba0
-- title:
--   T: indefinite Unitary Character eq one cayley Rotation
-- statement:
--   The T construction uses the indefinite Unitary Character eq one cayley Rotation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotationStatement.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotationStatement.lean#L8-L15

import Mathlib
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.indefiniteUnitaryCharacter_eq_one_cayleyRotation : ∀ (R S : ℕ) (χ : Mat R S → ℂ),
    (∀ g h : Mat R S, gᴴ * Jm R S * g = Jm R S → hᴴ * Jm R S * h = Jm R S → χ (g * h) = χ g * χ h) →
    ContinuousOn χ {g : Mat R S | gᴴ * Jm R S * g = Jm R S} →
    (∀ g : Mat R S, gᴴ * Jm R S * g = Jm R S → χ g ≠ 0) →
    ∀ (i0 : Fin R) (j0 : Fin S) (x : ℝ),
      χ (Matrix.fromBlocks (Matrix.diagonal (Function.update 1 i0 ((1 + 2 * Complex.I * x) / (1 - 2 * Complex.I * x)))) 0 0
        (Matrix.diagonal (Function.update 1 j0 ((1 - 2 * Complex.I * x) / (1 + 2 * Complex.I * x))))) = 1 := by sorry
