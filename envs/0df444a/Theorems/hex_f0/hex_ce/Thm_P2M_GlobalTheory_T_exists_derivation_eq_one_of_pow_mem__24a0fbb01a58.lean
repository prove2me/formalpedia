-- Prove2me | Theorems.hex_f0.hex_ce.Thm_P2M_GlobalTheory_T_exists_derivation_eq_one_of_pow_mem__24a0fbb01a58
-- name    : P2M_GlobalTheory_T_exists_derivation_eq_one_of_pow_mem__24a0fbb01a58
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:32:50.662978+00:00
-- url     : https://prove2.me/theorems/f0cec52c-820f-4666-8acd-2c61c0e9ed75
-- title:
--   P2 M Global Theory T exists derivation eq one of pow mem  24a0fbb01a58: P2 M Global Theory T exists derivation eq one of pow mem  24a0fbb01a58
-- statement:
--   The P2 M Global Theory T exists derivation eq one of pow mem  24a0fbb01a58 construction uses the P2 M Global Theory T exists derivation eq one of pow mem  24a0fbb01a58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationEqOneOfPowMemStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationEqOneOfPowMemStatement.lean#L5-L6

import Mathlib
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqOneOfPowMem
import Definitions.hex_8d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqOneOfPowMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_derivation_eq_one_of_pow_mem__24a0fbb01a58 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (L : Subfield K) (f : K), f ∉ L → f ^ p ∈ L → IntermediateField.adjoin L ({f} : Set K) = ⊤ → ∃ D : Derivation L K K, D f = 1 := by sorry

alias «GlobalTheory».«T».«exists_derivation_eq_one_of_pow_mem'» := P2M_GlobalTheory_T_exists_derivation_eq_one_of_pow_mem__24a0fbb01a58
