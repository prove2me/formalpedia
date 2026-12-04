-- Prove2me | Theorems.hex_fb.hex_a0.Thm_GlobalTheory_FunObj_GridChoice_SumOK_vCore_add
-- name    : GlobalTheory.FunObj.GridChoice.SumOK.vCore_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:31:45.882246+00:00
-- url     : https://prove2.me/theorems/fba0ff45-f581-50d7-8114-ac71b84f41de
-- title:
--   Sum OK: v Core add
-- statement:
--   The Sum OK construction uses the v Core add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/InvVolConjLevelOne.lean#L343-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/InvVolConjLevelOne.lean#L343-L348

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_ae.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MiddleNotMem
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc} (W : G.Weil)
open GlobalTheory.FunObj.GridChoice
variable {W} {U : Set T} (S : GridChoice W U) (t : T) (Φ : G.Datum)
variable {t Φ} {β : CosFam G t}
variable (t Φ)
variable {S t Φ}

theorem GlobalTheory.FunObj.GridChoice.SumOK.vCore_add (h : S.SumOK t Φ) (Ψ F F') : S.vCore t Φ Ψ (F + F') = S.vCore t Φ Ψ F + S.vCore t Φ Ψ F' := by sorry
