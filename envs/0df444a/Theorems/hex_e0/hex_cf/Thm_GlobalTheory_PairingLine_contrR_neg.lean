-- Prove2me | Theorems.hex_e0.hex_cf.Thm_GlobalTheory_PairingLine_contrR_neg
-- name    : GlobalTheory.PairingLine.contrR_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:12:10.820123+00:00
-- url     : https://prove2.me/theorems/e0cf485e-aa18-54d0-9915-d148e4c58fb2
-- title:
--   Pairing Line: contr R neg
-- statement:
--   The Pairing Line construction uses the contr R neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantPairingUniqueUpToScalar.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CovariantPairingUniqueUpToScalar.lean#L68-L73

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairing
import Definitions.hex_1c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescends
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_6f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CovariantPairingUniqueUpToScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairingLine
open GlobalTheory.PairingTensor

theorem GlobalTheory.PairingLine.contrR_neg {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (m : B →ₗ[ℂ] ℂ) (z : A ⊗[ℂ] B) : contrR (-m) z = -contrR m z := by sorry
