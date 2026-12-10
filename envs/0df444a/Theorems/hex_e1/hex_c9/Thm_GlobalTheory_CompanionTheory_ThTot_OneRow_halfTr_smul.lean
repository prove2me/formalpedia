-- Prove2me | Theorems.hex_e1.hex_c9.Thm_GlobalTheory_CompanionTheory_ThTot_OneRow_halfTr_smul
-- name    : GlobalTheory.CompanionTheory.ThTot.OneRow.halfTr_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:52:26.190597+00:00
-- url     : https://prove2.me/theorems/e1c9602e-2728-55b3-86bd-5367af24e60d
-- title:
--   One Row: half Tr smul
-- statement:
--   The One Row construction uses the half Tr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaTotal.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaTotal.lean#L123-L124

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_16.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaTotal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.ThTot
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.OneRow
variable {D : D7}

theorem GlobalTheory.CompanionTheory.ThTot.OneRow.halfTr_smul (a : AF D.host.F) (z : AE D) : halfTr (a • z) = a * halfTr z := by sorry
