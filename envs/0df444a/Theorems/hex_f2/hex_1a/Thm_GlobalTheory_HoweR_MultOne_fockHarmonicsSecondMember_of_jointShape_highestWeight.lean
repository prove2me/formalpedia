-- Prove2me | Theorems.hex_f2.hex_1a.Thm_GlobalTheory_HoweR_MultOne_fockHarmonicsSecondMember_of_jointShape_highestWeight
-- name    : GlobalTheory.HoweR.MultOne.fockHarmonicsSecondMember_of_jointShape_highestWeight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:21:36.699846+00:00
-- url     : https://prove2.me/theorems/f21aa450-800b-55f5-8d51-257571ad3f19
-- title:
--   Mult One: fock Harmonics Second Member of joint Shape highest Weight
-- statement:
--   The Mult One construction uses the fock Harmonics Second Member of joint Shape highest Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariants.lean#L29-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariants.lean#L29-L46

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_c2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFockJointHarmonicsHighestWeightOfShape
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_78.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR MvPolynomial GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.MultOne
variable {P Q R S : ℕ}

theorem GlobalTheory.HoweR.MultOne.fockHarmonicsSecondMember_of_jointShape_highestWeight {x : ℚ} {μ' : Ix R S → ℚ} (hJ : JointShape P Q R S (fun _ => x) μ') {f : Pol P Q R S}
    (h2 : f ∈ harm2 P Q R S) (hc : f ∈ GlobalTheory.FockScalarType.charSub P Q R S x)
    (hw : f ∈ hwSub (fockAct2 P Q R S) μ') : f ∈ harm1 P Q R S := by sorry
