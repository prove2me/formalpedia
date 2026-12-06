-- Prove2me | Theorems.hex_e0.hex_e8.Thm_GlobalTheory_Amp_SchurNorm_hsNormSq_smul
-- name    : GlobalTheory.Amp.SchurNorm.hsNormSq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:29:07.266228+00:00
-- url     : https://prove2.me/theorems/e0e81996-17d9-5d01-a0f8-626bbe098e21
-- title:
--   Schur Norm: hs Norm Sq smul
-- statement:
--   The Schur Norm construction uses the hs Norm Sq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHilbertSchmidtNormSqBesselAmplitudeLe.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHilbertSchmidtNormSqBesselAmplitudeLe.lean#L18-L25

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselMapRankOneFactorisationTranslateSpanStatement
import Definitions.hex_58.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelProjectorOnLineStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHsNormSqMatrixCoeffLeFormalDegreeStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegralStatement
import Definitions.hex_86.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNonzeroFixedOfSquareIntegrableBesselStatement
import Definitions.hex_ba.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHilbertSchmidtNormSqBesselAmplitudeLe
import Theorems.hex_37.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SchurNorm

theorem GlobalTheory.Amp.SchurNorm.hsNormSq_smul {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (t : ℂ) (A : Wq →L[ℂ] Wp) :
    hsNormSq (t • A) = ‖t‖ ^ 2 * hsNormSq A := by sorry
