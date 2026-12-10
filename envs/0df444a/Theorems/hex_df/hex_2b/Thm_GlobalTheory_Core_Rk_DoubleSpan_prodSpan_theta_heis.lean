-- Prove2me | Theorems.hex_df.hex_2b.Thm_GlobalTheory_Core_Rk_DoubleSpan_prodSpan_theta_heis
-- name    : GlobalTheory.Core.Rk.DoubleSpan.prodSpan_theta_heis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T05:07:49.580357+00:00
-- url     : https://prove2.me/theorems/df2ba6dc-cb7c-5cb4-a30f-bf3ed7aae3b0
-- title:
--   Double Span: prod Span theta heis
-- statement:
--   The Double Span construction uses the prod Span theta heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingMapSpanDenseHeisenbergStable.lean#L50-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingMapSpanDenseHeisenbergStable.lean#L50-L79

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_9e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionsSumUniformLimitProductSpan
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_c3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjugateWeilDatumHermitianSpaceNeg
import Definitions.hex_b5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapThetaIdentityAnyWeilData
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_d3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapSpanDenseHeisenbergStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.DoubleSpan
variable {D : D7}

theorem GlobalTheory.Core.Rk.DoubleSpan.prodSpan_theta_heis {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S A B : HSp D}
    (o : GlobalTheory.MixModel.OrthDec S A B) (W : HSp D) :
    (∀ g ∈ GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger.prodSpan (o.resS W) (IsThetaFunO ψ A W) (IsThetaFunO ψ B W), IsThetaFunO ψ S W g) ∧
    ∀ g ∈ GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger.prodSpan (o.resS W) (IsThetaFunO ψ A W) (IsThetaFunO ψ B W), ∀ w,
      heisO ψ S W w g ∈ GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger.prodSpan (o.resS W) (IsThetaFunO ψ A W) (IsThetaFunO ψ B W) := by sorry
