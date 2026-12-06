-- Prove2me | Theorems.hex_f4.hex_25.Thm_GlobalTheory_StepVec_prime_eq_of_idem
-- name    : GlobalTheory.StepVec.prime_eq_of_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:05:40.05089+00:00
-- url     : https://prove2.me/theorems/f4258fdd-323f-58ac-a6f9-37733a2d4b61
-- title:
--   Step Vec: prime eq of idem
-- statement:
--   The Step Vec construction uses the prime eq of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaChainStepVectorLocalPureTensor.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaChainStepVectorLocalPureTensor.lean#L33-L38

import Mathlib
import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_7a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondenceStatement
import Definitions.hex_cf.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionaryStatement
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
import Definitions.hex_6d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsLocalLevelAtPrimeOfLevelDatumStatement
import Definitions.hex_3e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelDatumValueEqProdLocalResidueValuesStatement
import Definitions.hex_68.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistDatumValueEqProdLocalResidueValuesStatement
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLevelDatumEqFunctionOfResidueReductionStatement
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTwistDatumEqFunctionOfResidueReductionStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitHalfResidueReductionFunctionEqFrameLocalStatement
import Definitions.hex_31.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdResidueFunctionsHalfSumIdempotentsStatement
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaChainStepVectorLocalPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.StepVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.StepVec.prime_eq_of_idem {a : AE D} {P P' : Formalism.L2.DIV.Pl D.host.E} (h : Formalism.L2.NTheta.IsIdemAt a P)
    (h' : Formalism.L2.NTheta.IsIdemAt a P') : P = P' := by sorry
