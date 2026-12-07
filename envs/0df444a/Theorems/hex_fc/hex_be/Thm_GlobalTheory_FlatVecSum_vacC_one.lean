-- Prove2me | Theorems.hex_fc.hex_be.Thm_GlobalTheory_FlatVecSum_vacC_one
-- name    : GlobalTheory.FlatVecSum.vacC_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:02.453774+00:00
-- url     : https://prove2.me/theorems/fcbe2b3d-31a4-5495-a2da-c61ebcc9abcf
-- title:
--   Flat Vec Sum: vac C one
-- statement:
--   The Flat Vec Sum construction uses the vac C one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLiftIsLiftPrincipalLevelDatumRealisation.lean#L93-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLiftIsLiftPrincipalLevelDatumRealisation.lean#L93-L104

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompTensorHalf
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubset
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (Vc Wc RealDat Face)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FlatVecSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType GlobalTheory.ExportType GlobalTheory.ConjTwist
variable {D : D7} {S T : HSp D}
open Classical

theorem GlobalTheory.FlatVecSum.vacC_one (B : Base S T) {ψ : Twist D Circle} (hQ : B.admitted ψ.Q) (κ : GA D T) :
    vacC B ψ 1 κ = (∏ PP ∈ B.G.Pg, B.G.muC PP (GeneralLinearGroup.det (redFn B.F.βT PP (Lev.finE T κ)))) *
      ((∏ PP ∈ B.de.Q, B.de.resC PP (GeneralLinearGroup.det (redFn B.F.βT PP (Lev.finE T κ)))) *
        ∏ PP ∈ ψ.Q, ψ.resC PP (GeneralLinearGroup.det (redFn B.F.βT PP (Lev.finE T κ)))) := by sorry
