-- Prove2me | Theorems.hex_e8.hex_b7.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_fin_two_finset_facts
-- name    : GlobalTheory.TorsionForm.OneVec.CurvPull.fin_two_finset_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:24:29.409601+00:00
-- url     : https://prove2.me/theorems/e8b7e792-92b5-596c-8bbe-5c270bab3808
-- title:
--   Curv Pull: fin two finset facts
-- statement:
--   The Curv Pull construction uses the fin two finset facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L256-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L256-L260

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
open GlobalTheory.TorsionForm.OneVec.StrPull

theorem GlobalTheory.TorsionForm.OneVec.CurvPull.fin_two_finset_facts : (Finset.univ : Finset (Fin (1 + 1))) ≠ {0} ∧ (Finset.univ : Finset (Fin (1 + 1))) ≠ {1} ∧
    (Finset.univ : Finset (Fin (1 + 1))).erase 0 = {1} ∧ (Finset.univ : Finset (Fin (1 + 1))).erase 1 = {0} ∧
    (Finset.univ.filter (fun x : Fin (1 + 1) => x = 0)).card = 1 ∧
    (({1} : Finset (Fin (1 + 1))).filter (fun x => x = 0)).card = 0 ∧
    ({0} : Finset (Fin (1 + 1))) ≠ {1} ∧ ({1} : Finset (Fin (1 + 1))) ≠ {0} := by sorry
