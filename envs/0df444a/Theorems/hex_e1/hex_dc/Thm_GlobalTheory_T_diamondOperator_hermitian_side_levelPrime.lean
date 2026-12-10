-- Prove2me | Theorems.hex_e1.hex_dc.Thm_GlobalTheory_T_diamondOperator_hermitian_side_levelPrime
-- name    : GlobalTheory.T.diamondOperator_hermitian_side_levelPrime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:16:42.66541+00:00
-- url     : https://prove2.me/theorems/e1dced60-7928-53f6-a66b-a4bcb9af6c40
-- title:
--   T: diamond Operator hermitian side level Prime
-- statement:
--   The T construction uses the diamond Operator hermitian side level Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondOperatorHermitianSideLevelPrimeStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondOperatorHermitianSideLevelPrimeStatement.lean#L15-L16

import Mathlib
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostPrimesOverLevelPlaceStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_2f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicConjugateCharacterStandardFormsStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_d2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrimeStatement
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diamondOperator_hermitian_side_levelPrime : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)) (F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)), (∀ u, I.StdF l Z u (F u) ∧ I.StdLvC l Z u (F u)) → CarH H F → ∀ u i v (a : (((I.rec7 l Z).mem u).A.Fv v)ˣ) (c : ((I.rec7 l Z).mem u).C.cls i), ∃ γ, i ≤ (I.rec7 l Z).R.m → DilCl (F u).atT (F u).lv i v a c γ ∧ AdOf H u i c (((I.rec7 l Z).fm u).dil i v a c) γ v := by sorry
