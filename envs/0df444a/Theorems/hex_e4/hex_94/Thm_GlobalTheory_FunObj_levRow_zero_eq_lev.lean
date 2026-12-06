-- Prove2me | Theorems.hex_e4.hex_94.Thm_GlobalTheory_FunObj_levRow_zero_eq_lev
-- name    : GlobalTheory.FunObj.levRow_zero_eq_lev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:03:30.774203+00:00
-- url     : https://prove2.me/theorems/e4943f86-8b49-5e34-8a56-0b79e9370cfe
-- title:
--   Fun Obj: lev Row zero eq lev
-- statement:
--   The Fun Obj construction uses the lev Row zero eq lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridRowLevelZeroInfUnitaryEqDatumLevel.lean#L156-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridRowLevelZeroInfUnitaryEqDatumLevel.lean#L156-L202

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintOfEntries
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_20.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasisStatement
import Definitions.hex_81.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGLConjPlaceOfSelfDualBaseFrameStatement
import Definitions.hex_2b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerReductionEqLocalReductionStatement
import Definitions.hex_3e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceTypePrimeDescriptionStatement
import Definitions.hex_eb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceOffTypePrimeDescriptionStatement
import Definitions.hex_08.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridRowLevelZeroInfUnitaryEqDatumLevel
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.FunObj
variable {D : D7}

theorem GlobalTheory.FunObj.levRow_zero_eq_lev : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) {U : Set T}
    (S : GridChoice W U) {μ₀ : T}, L.Is μ₀ → ∀ (t : T) (h : 0 ≤ D.R.m),
    HEq (S.levRow t 0 h ⊓ UA D.sp.cm (G.V (.grid 0 D.R.m)).gram) (lev D.sp.cm D.sp.X'.gram L.βX (L.datXt t)) := by sorry
