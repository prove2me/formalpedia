-- Prove2me | Theorems.hex_e2.hex_f4.Thm_GlobalTheory_Chain_ItPairCompare_mem_lamS
-- name    : GlobalTheory.Chain.ItPairCompare.mem_lamS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:38.295324+00:00
-- url     : https://prove2.me/theorems/e2f4c295-b308-53e7-80e7-12a0e02af5fb
-- title:
--   It Pair Compare: mem lam S
-- statement:
--   The It Pair Compare construction uses the mem lam S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L394-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L394-L401

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Chain.ItPairCompare.mem_lamS (k : Fin D.R.m) (τ : D.what₂.Tau) (x : ℚ) (s : Bool) :
    (x, s) ∈ lamS D k τ ↔ ∃ y : Idx D.R k, val (D.hc τ) _ y + (D.hc τ).e k = x ∧ sgn D.R _ y = s := by sorry
