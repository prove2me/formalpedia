-- Prove2me | Theorems.hex_ec.hex_e6.Thm_UpperTheory_cmType_trace_embedding_injective_of_linearEquiv
-- name    : UpperTheory.cmType_trace_embedding_injective_of_linearEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:35.463877+00:00
-- url     : https://prove2.me/theorems/ece6a54e-6543-5c38-a419-d243122b5250
-- title:
--   Upper Theory: cm Type trace embedding injective of linear Equiv
-- statement:
--   The Upper Theory construction uses the cm Type trace embedding injective of linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmTypeTraceEmbeddingInjectiveOfLinearEquiv.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmTypeTraceEmbeddingInjectiveOfLinearEquiv.lean#L8-L53

import Mathlib
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_OrientEv
import Definitions.hex_9b.hex_86.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldRealTensorBijectiveCmType
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmTypeTraceEmbeddingInjectiveOfLinearEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed UpperTheory.Gal.W2.Seed.Ori
open scoped TensorProduct

theorem UpperTheory.cmType_trace_embedding_injective_of_linearEquiv :
    TraceType → ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V] (β : V ≃ₗ[ℚ] (Fin n → E)), Function.Injective (Th (fun τ : Phi A => τ.1) (β : V →ₗ[ℚ] (Fin n → E))) := by sorry
