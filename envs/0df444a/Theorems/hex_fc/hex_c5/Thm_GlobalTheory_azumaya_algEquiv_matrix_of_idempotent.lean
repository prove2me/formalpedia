-- Prove2me | Theorems.hex_fc.hex_c5.Thm_GlobalTheory_azumaya_algEquiv_matrix_of_idempotent
-- name    : GlobalTheory.azumaya_algEquiv_matrix_of_idempotent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:21.07284+00:00
-- url     : https://prove2.me/theorems/fcc593ed-6e19-4cfa-b5e2-77fbb9833b46
-- title:
--   Global Theory: azumaya alg Equiv matrix of idempotent
-- statement:
--   The Global Theory construction uses the azumaya alg Equiv matrix of idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaAlgEquivMatrixOfIdempotent.lean#L80-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaAlgEquivMatrixOfIdempotent.lean#L80-L100

import Mathlib
import Definitions.hex_6e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.azumaya_algEquiv_matrix_of_idempotent :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ]
      [Module.Free A Λ] (n : ℕ), Module.finrank A Λ = n ^ 2 → ∀ e : Λ, IsIdempotentElem e →
      (∀ y : Λ, ∃ c : A, e * y * e = c • e) →
      (∃ (N : ℕ) (a b : Fin N → Λ), ∑ i, a i * e * b i = 1) →
      Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
