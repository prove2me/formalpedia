-- Prove2me | Theorems.hex_f3.hex_9d.Thm_GlobalTheory_VacSchurFin_vac_heisO_fin
-- name    : GlobalTheory.VacSchurFin.vac_heisO_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:40:34.708638+00:00
-- url     : https://prove2.me/theorems/f39d51a6-7fe9-5709-a671-ce4509b1d8e5
-- title:
--   Vac Schur Fin: vac heis O fin
-- statement:
--   The Vac Schur Fin construction uses the vac heis O fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFiniteHeisenbergFockVacuumThetaFunctions.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFiniteHeisenbergFockVacuumThetaFunctions.lean#L72-L83

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOrientedFiniteFixesFockPolynomialVecto
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalThetaFunctionsLevelFockDegree
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockCoefficientExtremalEqDiscreteSeries
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpaceStatement
import Definitions.hex_9f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionHeisenbergIrreducibleOrthogonalStatement
import Definitions.hex_f0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRealPointFockVacuumPairingScalarStatement
import Definitions.hex_7e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFiniteHeisenbergFockVacuumThetaFunctions
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.VacSchurFin
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}

theorem GlobalTheory.VacSchurFin.vac_heisO_fin (hθ : IsInfFam θ)
    {J : D.what₂.Tau → Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ}
    {u : WO S T} (hu : u.map (infPart D) = 0) {f : WO S T → ℂ}
    (hf : ∀ τ, IsFockVacAt (heisO ψ S T) θ τ (J τ) f) :
    ∀ τ, IsFockVacAt (heisO ψ S T) θ τ (J τ) (heisO ψ S T u f) := by sorry
