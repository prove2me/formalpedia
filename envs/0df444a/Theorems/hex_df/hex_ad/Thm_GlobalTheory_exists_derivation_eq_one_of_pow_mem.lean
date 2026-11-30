-- Prove2me | Theorems.hex_df.hex_ad.Thm_GlobalTheory_exists_derivation_eq_one_of_pow_mem
-- name    : GlobalTheory.exists_derivation_eq_one_of_pow_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:17.024637+00:00
-- url     : https://prove2.me/theorems/dfad6009-1c3a-5cd3-8aa1-5f6ea9b48580
-- title:
--   Global Theory: exists derivation eq one of pow mem
-- statement:
--   The Global Theory construction uses the exists derivation eq one of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationEqOneOfPowMem.lean#L8-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationEqOneOfPowMem.lean#L8-L63

import Mathlib
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqOneOfPowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
open Polynomial

theorem GlobalTheory.exists_derivation_eq_one_of_pow_mem : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (L : Subfield K) (f : K), f ∉ L → f ^ p ∈ L → IntermediateField.adjoin L ({f} : Set K) = ⊤ → ∃ D : Derivation L K K, D f = 1 := by sorry
