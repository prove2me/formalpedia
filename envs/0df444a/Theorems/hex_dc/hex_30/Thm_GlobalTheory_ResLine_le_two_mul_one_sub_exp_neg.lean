-- Prove2me | Theorems.hex_dc.hex_30.Thm_GlobalTheory_ResLine_le_two_mul_one_sub_exp_neg
-- name    : GlobalTheory.ResLine.le_two_mul_one_sub_exp_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T04:29:44.393713+00:00
-- url     : https://prove2.me/theorems/dc30c301-3f23-5462-8522-d3dfebecb275
-- title:
--   Res Line: le two mul one sub exp neg
-- statement:
--   The Res Line construction uses the le two mul one sub exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLintegralRpowLeOfShellBound.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLintegralRpowLeOfShellBound.lean#L21-L29

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine

theorem GlobalTheory.ResLine.le_two_mul_one_sub_exp_neg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ε ≤ 2 * (1 - Real.exp (-ε)) := by sorry
