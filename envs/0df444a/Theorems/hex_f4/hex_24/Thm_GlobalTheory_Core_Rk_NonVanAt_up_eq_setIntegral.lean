-- Prove2me | Theorems.hex_f4.hex_24.Thm_GlobalTheory_Core_Rk_NonVanAt_up_eq_setIntegral
-- name    : GlobalTheory.Core.Rk.NonVanAt.up_eq_setIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:57.854545+00:00
-- url     : https://prove2.me/theorems/f4240c72-f642-5419-9127-83b45e004eae
-- title:
--   Non Van At: up eq set Integral
-- statement:
--   The Non Van At construction uses the up eq set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftNonvanishingOnStringOfDefiniteDown.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftNonvanishingOnStringOfDefiniteDown.lean#L29-L44

import Mathlib
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftPairDefinitePlaceCharacterDataStatement
import Definitions.hex_8a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteScalarComponentIsCuspAndCongruenceFixedAStatement
import Definitions.hex_11.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarComponentParametersContainStringStatement
import Definitions.hex_4c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeStringGivesSimplePoleHypothesesStatement
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftFockVectorsSphericalPrincipalFixedStatement
import Definitions.hex_29.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealIntegralThetaLiftDefiniteFormNeZeroStatement
import Definitions.hex_83.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqSetIntegralFundamentalDomain
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftNonvanishingOnStringOfDefiniteDown
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift GlobalTheory.Core.Rk.Exh
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.NonVanAt

theorem GlobalTheory.Core.Rk.NonVanAt.up_eq_setIntegral {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {A W : HSp D} {χA χW : (AE D)ˣ →* Circle}
    {om : GlobalTheory.Core.Rk.IP.WRep A W} (hW : IsWeilDatumO ψ A W χA χW om) {m : Measure (GA D A)} {X : Set (GA D A)}
    (hm : m.IsHaarMeasure) (hX : IsFundamentalDomain (GQ A) X m) {f : WO A W → ℂ} (hf : IsThetaFunO ψ A W f)
    {u : GA D A → ℂ} (hu : GlobalTheory.AutomorphicL2Unitary.LeftInv (GQ A) u) (h : GA D W) :
    GlobalTheory.Core.Rk.IP.up om m f u h = ∫ g in X, thetaKO om g h f * u g ∂m := by sorry
