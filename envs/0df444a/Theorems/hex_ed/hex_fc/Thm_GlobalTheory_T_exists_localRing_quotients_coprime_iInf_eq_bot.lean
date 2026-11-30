-- Prove2me | Theorems.hex_ed.hex_fc.Thm_GlobalTheory_T_exists_localRing_quotients_coprime_iInf_eq_bot
-- name    : GlobalTheory.T.exists_localRing_quotients_coprime_iInf_eq_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:40:30.52418+00:00
-- url     : https://prove2.me/theorems/edfc7b24-0b18-4052-952c-665089152854
-- title:
--   T: exists local Ring quotients coprime i Inf eq bot
-- statement:
--   The T construction uses the exists local Ring quotients coprime i Inf eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEq
import Mathlib
import Definitions.hex_f7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEqStatement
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

theorem GlobalTheory.T.exists_localRing_quotients_coprime_iInf_eq_bot : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A] [Module.Finite ℤ_[ℓ] A], ∃ (ι : Type) (_ : Fintype ι) (I : ι → Ideal A), (∀ i, IsLocalRing (A ⧸ I i)) ∧ Pairwise (IsCoprime on I) ∧ ⨅ i, I i = ⊥ := by sorry
