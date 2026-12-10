-- Prove2me | Theorems.hex_f4.hex_71.Thm_P2M_GlobalTheory_FlatProdValue_continuous_psiUni__eb5ef622e766
-- name    : P2M_GlobalTheory_FlatProdValue_continuous_psiUni__eb5ef622e766
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:38:53.619563+00:00
-- url     : https://prove2.me/theorems/f471f583-f2e3-563b-a198-dcfd2fcc952f
-- title:
--   P2 M Global Theory Flat Prod Value continuous psi Uni  eb5ef622e766: P2 M Global Theory Flat Prod Value continuous psi Uni  eb5ef622e766
-- statement:
--   The P2 M Global Theory Flat Prod Value continuous psi Uni  eb5ef622e766 construction uses the P2 M Global Theory Flat Prod Value continuous psi Uni  eb5ef622e766 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatMapProductDatumEqUnitriangularIntegralBump.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatMapProductDatumEqUnitriangularIntegralBump.lean#L32-L43

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModel
import Definitions.hex_29.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionMixedCoordinateBumpMulCoreStatement
import Definitions.hex_ea.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTargetBumpMulCoreThetaExistsStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionDeterminedByMixedCoordinatesStatement
import Definitions.hex_47.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatMapProductDatumEqUnitriangularIntegralBump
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
open GlobalTheory GlobalTheory.FlatProdValue
variable {D : D7}

theorem P2M_GlobalTheory_FlatProdValue_continuous_psiUni__eb5ef622e766 {ψ : AddChar (AF D.host.F) ℂ} (hψ : Continuous ψ) (ρ : ℕ) :
    Continuous fun u : UX D ρ => psiUni ψ u.1 := by sorry

alias «GlobalTheory».«FlatProdValue».«continuous_psiUni'» := P2M_GlobalTheory_FlatProdValue_continuous_psiUni__eb5ef622e766
