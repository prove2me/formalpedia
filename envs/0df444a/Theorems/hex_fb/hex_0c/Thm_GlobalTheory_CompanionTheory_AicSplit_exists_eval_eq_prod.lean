-- Prove2me | Theorems.hex_fb.hex_0c.Thm_GlobalTheory_CompanionTheory_AicSplit_exists_eval_eq_prod
-- name    : GlobalTheory.CompanionTheory.AicSplit.exists_eval_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:47.207901+00:00
-- url     : https://prove2.me/theorems/fb0c6fbb-78b6-56ce-8162-8b461e09a4f1
-- title:
--   Aic Split: exists eval eq prod
-- statement:
--   The Aic Split construction uses the exists eval eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvalEqProdOfNatDegreeEq.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvalEqProdOfNatDegreeEq.lean#L43-L47

import Mathlib
import Definitions.hex_b9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvalEqProdOfNatDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AicSplit
open Polynomial

theorem GlobalTheory.CompanionTheory.AicSplit.exists_eval_eq_prod (B : Type) [CommRing B]
    (hB : ∀ p : Polynomial B, p.Monic → 0 < p.natDegree → ∃ a, p.eval a = 0)
    (P : Polynomial B) (hP : P.Monic) :
    ∃ b : Fin P.natDegree → B, ∀ a : B, P.eval a = ∏ j, (a - b j) := by sorry
