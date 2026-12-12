-- Prove2me | Theorems.hex_fe.hex_02.Thm_GlobalTheory_FirstRowEndLaw_stepType_laws
-- name    : GlobalTheory.FirstRowEndLaw.stepType_laws
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:36:33.212916+00:00
-- url     : https://prove2.me/theorems/fe02c18e-b42f-5240-a51f-65cc0bcfbf03
-- title:
--   First Row End Law: step Type laws
-- statement:
--   The First Row End Law construction uses the step Type laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlippedTensorEigenvalueLaws.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlippedTensorEigenvalueLaws.lean#L78-L100

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowMapVUpdateZero
import Definitions.hex_67.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EdgeFactorNeZero
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_a3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensor
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepType
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexWeilOrbitValueStatement
import Definitions.hex_2c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedTensorEigenvalueLaws
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData
open GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FirstRowEndLaw
open GlobalTheory.FunObj.GivenAdm
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {μ₀ : T} {G : GridData L sc} {t : T} {w : Pl D.host.E}

theorem GlobalTheory.FirstRowEndLaw.stepType_laws (hL : L.Is μ₀) (hw : w ∈ locPl G t) (j : ℕ) :
    (∀ i, (stepType L t w i).J = stepGroup L t w i) ∧
      ∃ ν : (Kw w)ˣ →* ℂˣ, (∀ x : (Kw w)ˣ, valuation (Kw w) (x : Kw w) = 1 → (locGrid G t w).mu (j + 1) x = (ν x)⁻¹) ∧
        HasTypes ν (stepType L t w j).toLevel (stepType L t w (j + 1)).toLevel (stepFn L t w j) := by sorry
