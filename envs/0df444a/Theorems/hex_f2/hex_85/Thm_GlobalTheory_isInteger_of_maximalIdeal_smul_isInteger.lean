-- Prove2me | Theorems.hex_f2.hex_85.Thm_GlobalTheory_isInteger_of_maximalIdeal_smul_isInteger
-- name    : GlobalTheory.isInteger_of_maximalIdeal_smul_isInteger
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:21.232791+00:00
-- url     : https://prove2.me/theorems/f285c92f-56b1-40bc-b15d-de86891af6f3
-- title:
--   Global Theory: is Integer of maximal Ideal smul is Integer
-- statement:
--   The Global Theory construction uses the is Integer of maximal Ideal smul is Integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegerOfMaximalIdealPowSmulIsInteger.lean#L8-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegerOfMaximalIdealPowSmulIsInteger.lean#L8-L70

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegerOfMaximalIdealPowSmulIsInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
open GlobalTheory

theorem GlobalTheory.isInteger_of_maximalIdeal_smul_isInteger (S : Type) [CommRing S] [IsRegularLocalRing S]
    (hdim : 2 ≤ ringKrullDim S) (c : FractionRing S)
    (hc : ∀ a ∈ maximalIdeal S, IsLocalization.IsInteger S (a • c)) :
    IsLocalization.IsInteger S c := by sorry
