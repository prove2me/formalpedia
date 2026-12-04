-- Prove2me | Theorems.hex_e4.hex_43.Thm_GlobalTheory_RowFun_coeff_mem_of_mul_eq
-- name    : GlobalTheory.RowFun.coeff_mem_of_mul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:14:26.830566+00:00
-- url     : https://prove2.me/theorems/e44304cc-4ce9-5e6f-b349-5b4dce51b4a7
-- title:
--   Row Fun: coeff mem of mul eq
-- statement:
--   The Row Fun construction uses the coeff mem of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantVectorToFunctionFormCoeffMemRange.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantVectorToFunctionFormCoeffMemRange.lean#L9-L34

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_00.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReprMemOfCoeff
import Definitions.hex_81.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
import Definitions.hex_10.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CovariantVectorToFunctionFormCoeffMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV MvPolynomial
open GlobalTheory GlobalTheory.RowFun

theorem GlobalTheory.RowFun.coeff_mem_of_mul_eq {s : Type} (K' : Subfield ℂ) (f P Q : MvPolynomial s ℂ) (hP : P ≠ 0)
    (hPK : ∀ m, coeff m P ∈ K') (hQ : ∀ m, coeff m Q ∈ K') (h : f * P = Q) :
    ∀ m, coeff m f ∈ K' := by sorry
