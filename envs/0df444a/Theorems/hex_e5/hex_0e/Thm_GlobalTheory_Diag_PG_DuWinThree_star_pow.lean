-- Prove2me | Theorems.hex_e5.hex_0e.Thm_GlobalTheory_Diag_PG_DuWinThree_star_pow
-- name    : GlobalTheory.Diag.PG.DuWinThree.star_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:46.898287+00:00
-- url     : https://prove2.me/theorems/e50ee50b-9d1a-50a9-978c-702baf914ca3
-- title:
--   Du Win Three: star pow
-- statement:
--   The Du Win Three construction uses the star pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DuWinThreeOfCount.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DuWinThreeOfCount.lean#L8-L14

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_4f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DuWinThreeOfCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Diag.PG
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DuWinThree

theorem GlobalTheory.Diag.PG.DuWinThree.star_pow {a G : ℝ} (ha : 0 < a) (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    (a ^ ((1 : ℝ) / n) * G ^ (-(2 : ℝ) / n)) ^ n = a / G ^ 2 := by sorry
