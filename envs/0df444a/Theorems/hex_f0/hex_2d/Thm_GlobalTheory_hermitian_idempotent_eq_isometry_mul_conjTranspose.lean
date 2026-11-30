-- Prove2me | Theorems.hex_f0.hex_2d.Thm_GlobalTheory_hermitian_idempotent_eq_isometry_mul_conjTranspose
-- name    : GlobalTheory.hermitian_idempotent_eq_isometry_mul_conjTranspose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:01.003267+00:00
-- url     : https://prove2.me/theorems/f02d91a9-0c7e-589d-bdb4-56c5f5e3d864
-- title:
--   Global Theory: hermitian idempotent eq isometry mul conj Transpose
-- statement:
--   The Global Theory construction uses the hermitian idempotent eq isometry mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianIdempotentEqIsometryMulConjTranspose.lean#L8-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianIdempotentEqIsometryMulConjTranspose.lean#L8-L78

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_74.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianIdempotentEqIsometryMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory

theorem GlobalTheory.hermitian_idempotent_eq_isometry_mul_conjTranspose :
    ∀ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ), Rᴴ = R → R * R = R →
      ∃ (r : ℕ) (P : Matrix (Fin n) (Fin r) ℂ), Pᴴ * P = 1 ∧ P * Pᴴ = R := by sorry
