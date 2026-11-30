-- Prove2me | Theorems.hex_e5.hex_82.Thm_GlobalTheory_T_azumaya_matrix_of_finite_padic_algebra_of_local
-- name    : GlobalTheory.T.azumaya_matrix_of_finite_padic_algebra_of_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:14:14.265311+00:00
-- url     : https://prove2.me/theorems/e582ea82-2236-5f32-85ad-2475981b365b
-- title:
--   T: azumaya matrix of finite padic algebra of local
-- statement:
--   The T construction uses the azumaya matrix of finite padic algebra of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement.lean#L5-L11

import Mathlib
import Definitions.hex_1e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocal
import Mathlib
import Definitions.hex_5c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.azumaya_matrix_of_finite_padic_algebra_of_local : (∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A)) →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
