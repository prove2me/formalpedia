-- Prove2me | Theorems.hex_fc.hex_ee.Thm_GlobalTheory_DualWeylTensor_sqAct_invTr
-- name    : GlobalTheory.DualWeylTensor.sqAct_invTr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:20:05.789144+00:00
-- url     : https://prove2.me/theorems/fceeb9a0-ac29-5e79-b860-f34f6613b687
-- title:
--   Dual Weyl Tensor: sq Act inv Tr
-- statement:
--   The Dual Weyl Tensor construction uses the sq Act inv Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylKTypeTensorEqContragredientTranslatesSpan.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylKTypeTensorEqContragredientTranslatesSpan.lean#L76-L94

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimUnitaryKTypeEqDualWeylModule
import Definitions.hex_8a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorWeylModuleMapsInjectiveOnPureSpan
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsBranchingMapEquivariantNonzeroCommon
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_13.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylKTypeTensorEqContragredientTranslatesSpan
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open GlobalTheory.ChiGrid GlobalTheory.RowReal GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DualWeylTensor
open MvPolynomial

theorem GlobalTheory.DualWeylTensor.sqAct_invTr {n : ℕ} (lam : Formalism.BasicNotions.DomWeight n) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (f : MvPolynomial (Fin n × Fin n) ℂ) :
    Formalism.BasicNotions.sqAct ℂ n lam (Formalism.BasicNotions.inside₂ ℂ n (GlobalTheory.Branching.unitaryIncl n u)) f =
      ((u : Matrix (Fin n) (Fin n) ℂ).det ^ (-lam.detShift)) • Formalism.GradedWeylDivisibility.rowAct ℂ (u : Matrix (Fin n) (Fin n) ℂ)ᴴ f := by sorry
