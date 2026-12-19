-- Prove2me | Theorems.hex_fe.hex_ff.Thm_GlobalTheory_HeightCounting_SerCopy_preAt_congr
-- name    : GlobalTheory.HeightCounting.SerCopy.preAt_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T08:47:27.724833+00:00
-- url     : https://prove2.me/theorems/feff9769-fefe-5679-b521-9bdfc54ac821
-- title:
--   Ser Copy: pre At congr
-- statement:
--   The Ser Copy construction uses the pre At congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNewTwistLamFull.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNewTwistLamFull.lean#L97-L102

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumEq
import Definitions.hex_cb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScalarP
import Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTauFamily
import Definitions.hex_7b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedEqDatTw
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedStateTransportHeqLevelsStatement
import Definitions.hex_85.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondStepNoFormsOutsideLiftRange
import Definitions.hex_83.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceOfLocalAdmissibleStatement
import Definitions.hex_f6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistDataLowerBlockUniversalCharacterStatement
import Definitions.hex_36.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNewThetaDataSeriesClassSumsLatticesStatement
import Definitions.hex_bc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNewTwistLamFull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting.Up GlobalTheory.Mem.R3.Tr
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCopy
variable {K : Ctx} {B : GlobalTheory.Mem.Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}

theorem GlobalTheory.HeightCounting.SerCopy.preAt_congr {Z : w.Lt} {z z' : Dat (w.st Z) w.I P.hX T P.Wt} {Rw Rw' Pq Pq'} {α α' : Type} {h₀ : α} {h₀' : α'}
    {eig eig' θ θ'} (e0 : z = z') (e1 : Rw = Rw') (e2 : Pq = Pq') (e3 : HEq h₀ h₀') (e4 : eig = eig') (e5 : θ = θ')
    (h : PreAt (P := P) z Rw Pq h₀ eig θ) : PreAt (P := P) z' Rw' Pq' h₀' eig' θ' := by sorry
