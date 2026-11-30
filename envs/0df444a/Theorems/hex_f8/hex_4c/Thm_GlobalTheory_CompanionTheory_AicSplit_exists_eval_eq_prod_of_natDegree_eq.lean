-- Prove2me | Theorems.hex_f8.hex_4c.Thm_GlobalTheory_CompanionTheory_AicSplit_exists_eval_eq_prod_of_natDegree_eq
-- name    : GlobalTheory.CompanionTheory.AicSplit.exists_eval_eq_prod_of_natDegree_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:06.253468+00:00
-- url     : https://prove2.me/theorems/f84ce205-780d-547a-9fa3-0c499c1b91fc
-- title:
--   Aic Split: exists eval eq prod of nat Degree eq
-- statement:
--   The Aic Split construction uses the exists eval eq prod of nat Degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvalEqProdOfNatDegreeEq.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvalEqProdOfNatDegreeEq.lean#L7-L41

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

theorem GlobalTheory.CompanionTheory.AicSplit.exists_eval_eq_prod_of_natDegree_eq {B : Type} [CommRing B]
    (hB : ∀ p : Polynomial B, p.Monic → 0 < p.natDegree → ∃ a, p.eval a = 0) (d : ℕ) :
    ∀ P : Polynomial B, P.Monic → P.natDegree = d →
      ∃ b : Fin d → B, ∀ a : B, P.eval a = ∏ j, (a - b j) := by sorry
