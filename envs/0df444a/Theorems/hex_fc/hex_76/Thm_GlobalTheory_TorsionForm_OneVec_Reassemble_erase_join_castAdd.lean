-- Prove2me | Theorems.hex_fc.hex_76.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_erase_join_castAdd
-- name    : GlobalTheory.TorsionForm.OneVec.Reassemble.erase_join_castAdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:08:11.278407+00:00
-- url     : https://prove2.me/theorems/fc762939-e578-5df9-8801-d92351d4f231
-- title:
--   Reassemble: erase join cast Add
-- statement:
--   The Reassemble construction uses the erase join cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLambdaPullRhoIdentity.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLambdaPullRhoIdentity.lean#L52-L58

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble

theorem GlobalTheory.TorsionForm.OneVec.Reassemble.erase_join_castAdd {m g : ℕ} (S : Finset (Fin m)) (Z : Finset (Fin g)) (i : Fin m) :
    (join S Z).erase (Fin.castAdd g i) = join (S.erase i) Z := by sorry
