-- Prove2me | Theorems.hex_e7.hex_f6.Thm_GlobalTheory_IPFConv_thetaKO_left_snd
-- name    : GlobalTheory.IPFConv.thetaKO_left_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:45:44.776597+00:00
-- url     : https://prove2.me/theorems/e7f66519-a1a9-5141-be68-27c8773d26af
-- title:
--   IPFConv: theta KO left snd
-- statement:
--   The IPFConv construction uses the theta KO left snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerProductFormulaDefiniteOfRallisConverge.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerProductFormulaDefiniteOfRallisConverge.lean#L31-L39

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftPairPositiveDefiniteWittIndexZeroCartanStatement
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaDatumFockVectorsAreFockVectorsStatement
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralUnitaryAdelicEqSumFiniteCosetsRealIntegrStatement
import Definitions.hex_50.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonPrincipalLevelContinuousRightInvariantStatement
import Definitions.hex_0f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousWeilCoefficientFockVectorsStatement
import Definitions.hex_99.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatumStatement
import Definitions.hex_11.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerProductFormulaDefiniteOfRallisConverge
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.LiftRows GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IPFConv

theorem GlobalTheory.IPFConv.thetaKO_left_snd {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hω : IsWeilDatumO ψ V W χV χW ω)
    {φ : WO V W → ℂ} (hf : IsThetaFunO ψ V W φ) (h : GA D V) :
    GlobalTheory.AutomorphicL2Unitary.LeftInv (GQ W) (fun g => thetaKO ω h g φ) := by sorry
