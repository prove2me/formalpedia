-- Prove2me | Theorems.hex_fa.hex_40.Thm_GlobalTheory_T_exists_coords_range_idempotent_of_retract
-- name    : GlobalTheory.T.exists_coords_range_idempotent_of_retract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:27.936617+00:00
-- url     : https://prove2.me/theorems/fa4001f7-8dd7-4163-8f9b-e831e749c5f8
-- title:
--   T: exists coords range idempotent of retract
-- statement:
--   The T construction uses the exists coords range idempotent of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsRangeIdempotentOfRetractStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsRangeIdempotentOfRetractStatement.lean#L6-L14

import Mathlib
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsRangeIdempotentOfRetract
import Mathlib
import Definitions.hex_9d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsRangeIdempotentOfRetractStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coords_range_idempotent_of_retract : ∀ {C : Type} [CommRing C] [IsLocalRing C] (I : Ideal C), I ≠ ⊤ →
  ∀ {W : Type u} [AddCommGroup W] [Module C W] (m : ℕ) (s : W →ₗ[C] (Fin m → C ⧸ I))
  (r : (Fin m → C ⧸ I) →ₗ[C] W), r ∘ₗ s = LinearMap.id →
  ∀ (p : Module.End C W), p * p = p →
  ∃ (n : ℕ) (b : Fin n → W) (f : Fin n → W →ₗ[C] C ⧸ I),
    (∀ k, b k ∈ LinearMap.range p) ∧ (∀ k w, f k (p w) = f k w) ∧
    (∀ j k, f j (b k) = if j = k then 1 else 0) ∧
    (∀ w ∈ LinearMap.range p, (∀ k, f k w = 0) → w = 0) := by sorry
