-- Prove2me | Theorems.hex_e2.hex_bf.Thm_P2M_GlobalTheory_TowerResNonzero_midPart_zero__e097cf0f6894
-- name    : P2M_GlobalTheory_TowerResNonzero_midPart_zero__e097cf0f6894
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:43.982533+00:00
-- url     : https://prove2.me/theorems/e2bf1b26-c32a-5a81-a2c2-29af8ff439ae
-- title:
--   P2 M Global Theory Tower Res Nonzero mid Part zero  e097cf0f6894: P2 M Global Theory Tower Res Nonzero mid Part zero  e097cf0f6894
-- statement:
--   The P2 M Global Theory Tower Res Nonzero mid Part zero  e097cf0f6894 construction uses the P2 M Global Theory Tower Res Nonzero mid Part zero  e097cf0f6894 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaFunctionIsotropicRestrictionNeZero.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaFunctionIsotropicRestrictionNeZero.lean#L71-L72

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_07.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionEqUnitSmulOfDiagonalCoefficientEq
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_c0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionIsotropicRestrictionNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TowerResNonzero
variable {D : D7}

theorem P2M_GlobalTheory_TowerResNonzero_midPart_zero__e097cf0f6894 {V V' W : HSp D} (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E) :
    midPart V V' W B (0 : WO V' W) = 0 := by sorry

alias «GlobalTheory».«TowerResNonzero».«midPart_zero'» := P2M_GlobalTheory_TowerResNonzero_midPart_zero__e097cf0f6894
