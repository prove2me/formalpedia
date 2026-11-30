-- Prove2me | Theorems.hex_e4.hex_3e.Thm_GlobalTheory_T_algEquiv_matrix_glue_crt
-- name    : GlobalTheory.T.algEquiv_matrix_glue_crt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:13.216845+00:00
-- url     : https://prove2.me/theorems/e43e8eb1-46df-40d7-98d4-87a18c1c70c9
-- title:
--   T: alg Equiv matrix glue crt
-- statement:
--   The T construction uses the alg Equiv matrix glue crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgEquivMatrixGlueCrtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgEquivMatrixGlueCrtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrt
import Mathlib
import Definitions.hex_23.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algEquiv_matrix_glue_crt : ∀ (A Λ : Type) [CommRing A] [Ring Λ] [Algebra A Λ] (ι : Type) [Fintype ι] (I : ι → Ideal A), Pairwise (IsCoprime on I) → ⨅ i, I i = ⊥ → ∀ (n : ℕ), (∀ i, Nonempty ((A ⧸ I i) ⊗[A] Λ ≃ₐ[A ⧸ I i] Matrix (Fin n) (Fin n) (A ⧸ I i))) → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
