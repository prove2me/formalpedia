-- Prove2me | Theorems.hex_ff.hex_ce.Thm_GlobalTheory_CompanionTheory_RSEuler_summable_cst
-- name    : GlobalTheory.CompanionTheory.RSEuler.summable_cst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:41.33708+00:00
-- url     : https://prove2.me/theorems/ffcea93b-3996-59b5-93fe-bcc47da6c4be
-- title:
--   RSEuler: summable cst
-- statement:
--   The RSEuler construction uses the summable cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L32-L38

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset

theorem GlobalTheory.CompanionTheory.RSEuler.summable_cst : Summable fun n : ℕ => ((n : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ n := by sorry
