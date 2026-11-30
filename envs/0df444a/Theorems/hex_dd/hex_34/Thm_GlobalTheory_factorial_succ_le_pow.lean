-- Prove2me | Theorems.hex_dd.hex_34.Thm_GlobalTheory_factorial_succ_le_pow
-- name    : GlobalTheory.factorial_succ_le_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:17.298972+00:00
-- url     : https://prove2.me/theorems/dd347722-66f0-58a2-a5a0-f2d07808d6b2
-- title:
--   Global Theory: factorial succ le pow
-- statement:
--   The Global Theory construction uses the factorial succ le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L34-L39

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.factorial_succ_le_pow (n : ℕ) : (n + 1).factorial ≤ (n + 1) ^ n := by sorry
