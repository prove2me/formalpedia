-- Prove2me | Theorems.hex_ec.hex_c2.Thm_GlobalTheory_T_eichlerIntegral_changeOfVariables_intMatrix_slash
-- name    : GlobalTheory.T.eichlerIntegral_changeOfVariables_intMatrix_slash
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:30.599196+00:00
-- url     : https://prove2.me/theorems/ecc2a6c1-a0a8-4499-98ed-c0739e2db3ac
-- title:
--   T: eichler Integral change Of Variables int Matrix slash
-- statement:
--   The T construction uses the eichler Integral change Of Variables int Matrix slash property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralChangeOfVariablesIntMatrixSlashStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralChangeOfVariablesIntMatrixSlashStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlash
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_ae.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlashStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eichlerIntegral_changeOfVariables_intMatrix_slash : ∀ (k : ℕ), 2 ≤ k → ∀ (f : ℍ → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → ∀ (β : Matrix (Fin 2) (Fin 2) ℤ), 0 < β.det → ∀ τ : ℍ, slP (k - 2) β (eichler (k - 2) f (toGL β • τ)) = eichler (k - 2) (f ∣[(k : ℤ)] toGL β) τ + slP (k - 2) β (eichler (k - 2) f (toGL β • UpperHalfPlane.I)) := by sorry
