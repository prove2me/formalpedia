-- Prove2me | Theorems.hex_fe.hex_23.Thm_GlobalTheory_SubQuotChTwo_ddbar_extTrace
-- name    : GlobalTheory.SubQuotChTwo.ddbar_extTrace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:23.145426+00:00
-- url     : https://prove2.me/theorems/fe236c61-12b9-5539-be24-cf96a93388ee
-- title:
--   Sub Quot Ch Two: ddbar ext Trace
-- statement:
--   The Sub Quot Ch Two construction uses the ddbar ext Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L105-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L105-L157

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotChTwo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
variable {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V}

theorem GlobalTheory.SubQuotChTwo.ddbar_extTrace (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det)
    (hz : z ∈ U) (ξ η ξ' η' : V) :
    ddbar (fun x => extTrace H x ξ' η') z ξ η = kappa *
      ((mdbar (fun x => homDel (gramS H) (gramQ H) (fun y => extFormAdj H y ξ') x ξ) z η *
          extForm H z η').trace +
        (homDel (gramS H) (gramQ H) (fun y => extFormAdj H y ξ') z ξ *
          mdbar (fun y => extForm H y η') z η).trace +
        (mdbar (fun y => extFormAdj H y ξ') z η *
          homDel (gramQ H) (gramS H) (fun y => extForm H y η') z ξ).trace +
        (extFormAdj H z ξ' *
          (homDel (gramQ H) (gramS H) (fun x => mdbar (fun y => extForm H y η') x η) z ξ -
            curv (gramS H) z ξ η * extForm H z η' + extForm H z η' * curv (gramQ H) z ξ η)).trace) := by sorry
