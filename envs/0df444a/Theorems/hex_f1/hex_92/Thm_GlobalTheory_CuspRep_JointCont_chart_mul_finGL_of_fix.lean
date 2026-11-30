-- Prove2me | Theorems.hex_f1.hex_92.Thm_GlobalTheory_CuspRep_JointCont_chart_mul_finGL_of_fix
-- name    : GlobalTheory.CuspRep.JointCont.chart_mul_finGL_of_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:07:26.165051+00:00
-- url     : https://prove2.me/theorems/f1925111-a1ee-54dc-9580-178b81acd83c
-- title:
--   Joint Cont: chart mul fin GL of fix
-- statement:
--   The Joint Cont construction uses the chart mul fin GL of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartUnipotentFderivContinuousOn.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartUnipotentFderivContinuousOn.lean#L40-L45

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.CuspRep.JointCont.chart_mul_finGL_of_fix (φ : Sm E a) (h : GA E a) (k : GL (Fin a) (Af E)) (hk : finRep E a k φ = φ) :
    chart φ.1 (h * finGL E a k) = chart φ.1 h := by sorry
