-- Prove2me | Theorems.hex_f6.hex_bf.Thm_P2M_GlobalTheory_T_herbrand_prime_order__311d03b4dbe8
-- name    : P2M_GlobalTheory_T_herbrand_prime_order__311d03b4dbe8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:07.221192+00:00
-- url     : https://prove2.me/theorems/f6bfcc33-e7b0-4809-9827-d8b6081482bc
-- title:
--   P2 M Global Theory T herbrand prime order  311d03b4dbe8: P2 M Global Theory T herbrand prime order  311d03b4dbe8
-- statement:
--   The P2 M Global Theory T herbrand prime order  311d03b4dbe8 construction uses the P2 M Global Theory T herbrand prime order  311d03b4dbe8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HerbrandPrimeOrderStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HerbrandPrimeOrderStatement.lean#L7-L8

import Mathlib
import Definitions.hex_74.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HerbrandPrimeOrder
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HerbrandPrimeOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_herbrand_prime_order__311d03b4dbe8 : ∀ (p : ℕ) (A : Type) [CommGroup A] (σ : A →* A), p.Prime → (∀ a, σ^[p] a = a) → pIdx p (⊤ : Subgroup A) ≠ 0 → pTor p (⊤ : Subgroup A) ≠ 0 → (nrm σ p).range.relIndex (fix σ) ≠ 0 ∧ (dif σ).range.relIndex (nrm σ p).ker ≠ 0 ∧ pIdx p (fix σ) ≠ 0 ∧ pTor p (fix σ) ≠ 0 ∧ (nrm σ p).range.relIndex (fix σ) ^ (p - 1) * pIdx p (⊤ : Subgroup A) * pTor p (fix σ) ^ p = (dif σ).range.relIndex (nrm σ p).ker ^ (p - 1) * pTor p (⊤ : Subgroup A) * pIdx p (fix σ) ^ p := by sorry

alias «GlobalTheory».«T».«herbrand_prime_order'» := P2M_GlobalTheory_T_herbrand_prime_order__311d03b4dbe8
