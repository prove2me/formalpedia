-- Prove2me | Theorems.hex_e6.hex_8b.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__k_d8c8116e9492
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__k_d8c8116e9492
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:11:32.201941+00:00
-- url     : https://prove2.me/theorems/e68ba6fc-5031-5d4f-b83c-2b498024f205
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  k d8c8116e9492: P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  k d8c8116e9492
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  k d8c8116e9492 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  k d8c8116e9492 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKKfpGeoLine.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKKfpGeoLine.lean#L34-L53

import Definitions.hex_24.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoLine
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_01.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKrdPlace
import Definitions.hex_b5.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKKfpGeoRot
import Definitions.hex_ca.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfpGeo
import Definitions.hex_04.hex_06.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKKfpGeoLine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__k_d8c8116e9492 (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) (t : ℝ) {W : Mx F E d.m d.n} (hW : finOne F • W = 0) (z : ℂ) :
    actB (cA σ) (_root_.PositivityTheory.SiegelWeilFormula.KFP.rot_k R t) (_root_.PositivityTheory.SiegelWeilFormula.KFP.vline_k R W z) = _root_.PositivityTheory.SiegelWeilFormula.KFP.vline_k R W (Complex.exp (-(t * Complex.I)) * z) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«actB_rot_vline'_k» := P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__k_d8c8116e9492
