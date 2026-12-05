-- Prove2me | Theorems.hex_e5.hex_7c.Thm_P2M_GlobalTheory_ThLoc_ModelThree_c__model_c8c6b43dec4b
-- name    : P2M_GlobalTheory_ThLoc_ModelThree_c__model_c8c6b43dec4b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:49:31.770801+00:00
-- url     : https://prove2.me/theorems/e57c4d2d-40f9-51f4-869a-a3bad2f6a677
-- title:
--   P2 M Global Theory Th Loc Model Three c  model c8c6b43dec4b: P2 M Global Theory Th Loc Model Three c  model c8c6b43dec4b
-- statement:
--   The P2 M Global Theory Th Loc Model Three c  model c8c6b43dec4b construction uses the P2 M Global Theory Th Loc Model Three c  model c8c6b43dec4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOneOfDisc.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOneOfDisc.lean#L101-L104

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOneOfDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.ModelThree

theorem P2M_GlobalTheory_ThLoc_ModelThree_c__model_c8c6b43dec4b {K : Type} [Field K] (α β : K) :
    (twoTorsionModel α β).c₆ = 64 * (α + β) ^ 3 - 288 * (α + β) * (α * β) := by sorry

alias «GlobalTheory».«ThLoc».«ModelThree».«c₆_model» := P2M_GlobalTheory_ThLoc_ModelThree_c__model_c8c6b43dec4b
