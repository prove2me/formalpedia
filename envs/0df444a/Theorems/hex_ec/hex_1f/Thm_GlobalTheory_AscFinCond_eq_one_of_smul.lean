-- Prove2me | Theorems.hex_ec.hex_1f.Thm_GlobalTheory_AscFinCond_eq_one_of_smul
-- name    : GlobalTheory.AscFinCond.eq_one_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:14.32478+00:00
-- url     : https://prove2.me/theorems/ec1f3084-0bbd-5eae-8892-29f97665fb42
-- title:
--   Asc Fin Cond: eq one of smul
-- statement:
--   The Asc Fin Cond construction uses the eq one of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingConditionsOfFlatMapWeilActionNeZero.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingConditionsOfFlatMapWeilActionNeZero.lean#L61-L68

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatMapHeisenbergAndHomTransformationStatement
import Definitions.hex_30.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralStripEqZeroOfRealModulationVanishing
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingConditionsOfFlatMapWeilActionNeZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFinCond
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.AscFinCond.eq_one_of_smul {α : Type} {F : α → ℂ} (hF : F ≠ 0) {c c' : ℂ} (h : c • F = c' • F) : c = c' := by sorry
