-- Prove2me | Theorems.hex_f4.hex_33.Thm_P2M_GlobalTheory_T_isInteger_of_maximalIdeal_pow_smul_isInteger__c60fe7585226
-- name    : P2M_GlobalTheory_T_isInteger_of_maximalIdeal_pow_smul_isInteger__c60fe7585226
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:55:56.810682+00:00
-- url     : https://prove2.me/theorems/f433e47f-12f1-53fe-b63a-b7e7bb944568
-- title:
--   P2 M Global Theory T is Integer of maximal Ideal pow smul is Integer  c60fe7585226: P2 M Global Theory T is Integer of maximal Ideal pow smul is Integer  c60fe7585226
-- statement:
--   The P2 M Global Theory T is Integer of maximal Ideal pow smul is Integer  c60fe7585226 construction uses the P2 M Global Theory T is Integer of maximal Ideal pow smul is Integer  c60fe7585226 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegerOfMaximalIdealPowSmulIsIntegerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegerOfMaximalIdealPowSmulIsIntegerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegerOfMaximalIdealPowSmulIsInteger
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegerOfMaximalIdealPowSmulIsIntegerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isInteger_of_maximalIdeal_pow_smul_isInteger__c60fe7585226 : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S], 2 ≤ ringKrullDim S → ∀ (k : ℕ) (c : FractionRing S), (∀ a ∈ maximalIdeal S ^ k, IsLocalization.IsInteger S (a • c)) → IsLocalization.IsInteger S c := by sorry

alias «GlobalTheory».«T».«isInteger_of_maximalIdeal_pow_smul_isInteger'» := P2M_GlobalTheory_T_isInteger_of_maximalIdeal_pow_smul_isInteger__c60fe7585226
