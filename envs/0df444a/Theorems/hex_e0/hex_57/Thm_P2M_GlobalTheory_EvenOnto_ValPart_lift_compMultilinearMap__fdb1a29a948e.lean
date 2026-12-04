-- Prove2me | Theorems.hex_e0.hex_57.Thm_P2M_GlobalTheory_EvenOnto_ValPart_lift_compMultilinearMap__fdb1a29a948e
-- name    : P2M_GlobalTheory_EvenOnto_ValPart_lift_compMultilinearMap__fdb1a29a948e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:12.777009+00:00
-- url     : https://prove2.me/theorems/e0570fcc-8afc-5e17-ba3a-f3ab91ab9b31
-- title:
--   P2 M Global Theory Even Onto Val Part lift comp Multilinear Map  fdb1a29a948e: P2 M Global Theory Even Onto Val Part lift comp Multilinear Map  fdb1a29a948e
-- statement:
--   The P2 M Global Theory Even Onto Val Part lift comp Multilinear Map  fdb1a29a948e construction uses the P2 M Global Theory Even Onto Val Part lift comp Multilinear Map  fdb1a29a948e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspMultiplicityMemSphericalEigenPartOfValuePara.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspMultiplicityMemSphericalEigenPartOfValuePara.lean#L33-L39

import Mathlib
import Definitions.hex_16.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ChainParSucc
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalOperatorEigenvaluesDeterminedByParams
import Definitions.hex_4a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStageLevelSphericalOffSet
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_b5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityValuesContinuousBoundedHeckeConjStatement
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityVanishingAndSameParamsSubspaceStatement
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_92.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspMultiplicityMemSphericalEigenPartOfValuePara
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.EvenOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EvenOnto GlobalTheory.EvenOnto.ValPart

theorem P2M_GlobalTheory_EvenOnto_ValPart_lift_compMultilinearMap__fdb1a29a948e {ι : Type*} [Fintype ι] {Mi : ι → Type*} [∀ i, AddCommGroup (Mi i)] [∀ i, Module ℂ (Mi i)]
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) (T : MultilinearMap ℂ Mi E) :
    PiTensorProduct.lift (L.compMultilinearMap T) = L ∘ₗ PiTensorProduct.lift T := by sorry

alias «GlobalTheory».«EvenOnto».«ValPart».«lift_compMultilinearMap'» := P2M_GlobalTheory_EvenOnto_ValPart_lift_compMultilinearMap__fdb1a29a948e
