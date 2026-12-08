-- Prove2me | Theorems.hex_e0.hex_f9.Thm_GlobalTheory_IPFConv_integrableOn_of_quot
-- name    : GlobalTheory.IPFConv.integrableOn_of_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:45:50.081972+00:00
-- url     : https://prove2.me/theorems/e0f944f6-b5b1-50ca-8561-2d05392054e9
-- title:
--   IPFConv: integrable On of quot
-- statement:
--   The IPFConv construction uses the integrable On of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerProductFormulaDefiniteOfRallisConverge.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerProductFormulaDefiniteOfRallisConverge.lean#L23-L29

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
import Theorems.hex_b1.hex_2d.Thm_GlobalTheory_SigmaConj_EndSer_descend
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend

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

theorem GlobalTheory.IPFConv.integrableOn_of_quot {D : D7} {V : HSp D} {μ : Measure (GA D V)} [μ.IsMulLeftInvariant]
    {𝓕 : Set (GA D V)} (hFD : IsFundamentalDomain (GQ V) 𝓕 μ) {φ : GA D V → ℂ}
    (hφ : GlobalTheory.AutomorphicL2Unitary.LeftInv (GQ V) φ)
    (h : Integrable (GlobalTheory.AutomorphicL2Unitary.descend (GQ V) φ) (GlobalTheory.AutomorphicL2Unitary.quotMeasure (GQ V) μ)) : IntegrableOn φ 𝓕 μ := by sorry
