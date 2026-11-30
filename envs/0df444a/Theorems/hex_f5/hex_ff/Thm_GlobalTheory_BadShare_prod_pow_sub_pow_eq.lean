-- Prove2me | Theorems.hex_f5.hex_ff.Thm_GlobalTheory_BadShare_prod_pow_sub_pow_eq
-- name    : GlobalTheory.BadShare.prod_pow_sub_pow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:14.216444+00:00
-- url     : https://prove2.me/theorems/f5ff15f0-850f-4946-84f0-89c8fff9033b
-- title:
--   Bad Share: prod pow sub pow eq
-- statement:
--   The Bad Share construction uses the prod pow sub pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGeneralLinearGroupPrimeField.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGeneralLinearGroupPrimeField.lean#L7-L17

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGeneralLinearGroupPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare

theorem GlobalTheory.BadShare.prod_pow_sub_pow_eq (g N : ℕ) :
    ∏ i ∈ Finset.range N, (g ^ N - g ^ i)
      = g ^ (N * (N - 1) / 2) * ∏ i ∈ Finset.range N, (g ^ (i + 1) - 1) := by sorry
