-- Prove2me | Theorems.hex_f5.hex_8e.Thm_GlobalTheory_exists_nat_det_ne_zero_affine
-- name    : GlobalTheory.exists_nat_det_ne_zero_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:49.397153+00:00
-- url     : https://prove2.me/theorems/f58ee4c9-ab5f-4ee5-bfd9-764bd02d32a4
-- title:
--   Global Theory: exists nat det ne zero affine
-- statement:
--   The Global Theory construction uses the exists nat det ne zero affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L15-L34

import Mathlib
import Definitions.hex_fd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNatCoeffsDetSumSmulNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Polynomial
open GlobalTheory

theorem GlobalTheory.exists_nat_det_ne_zero_affine {K : Type} [Field K] [CharZero K] {m : ℕ}
    (U V : Matrix (Fin m) (Fin m) K) (t : K) (h : (U + t • V).det ≠ 0) :
    ∃ k : ℕ, (U + (k : K) • V).det ≠ 0 := by sorry
