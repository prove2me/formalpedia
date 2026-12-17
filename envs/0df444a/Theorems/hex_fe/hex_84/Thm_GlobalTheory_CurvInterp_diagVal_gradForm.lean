-- Prove2me | Theorems.hex_fe.hex_84.Thm_GlobalTheory_CurvInterp_diagVal_gradForm
-- name    : GlobalTheory.CurvInterp.diagVal_gradForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:43:28.30666+00:00
-- url     : https://prove2.me/theorems/fe84dc31-cbc6-5028-8bd3-23d246bcffe1
-- title:
--   Curv Interp: diag Val grad Form
-- statement:
--   The Curv Interp construction uses the diag Val grad Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPlurisubharmonicCorrection.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPlurisubharmonicCorrection.lean#L98-L114

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHoldsStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_34.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBoundStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAtStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSncStatement
import Definitions.hex_a4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_20.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExistStatement
import Definitions.hex_7b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifferenceStatement
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransferStatement
import Definitions.hex_0e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlagStatement
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGoodStatement
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdaptedStatement
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratesChartEstimateStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbeddingStatement
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBoundStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open Filter Topology
open scoped ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram

theorem GlobalTheory.CurvInterp.diagVal_gradForm {e : ℕ} {r : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (hr : DifferentiableAt ℝ r z) (ξ : Fin e → ℂ) :
    diagVal (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2)) ξ =
      1 / Real.pi * (((fderiv ℝ r z ξ) ^ 2 + (fderiv ℝ r z (Complex.I • ξ)) ^ 2) / 4) / r z ^ 2 / 2 := by sorry
