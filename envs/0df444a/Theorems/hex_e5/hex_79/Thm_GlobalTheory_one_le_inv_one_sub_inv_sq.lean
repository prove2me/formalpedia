-- Prove2me | Theorems.hex_e5.hex_79.Thm_GlobalTheory_one_le_inv_one_sub_inv_sq
-- name    : GlobalTheory.one_le_inv_one_sub_inv_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:01.11278+00:00
-- url     : https://prove2.me/theorems/e579822d-2c93-5d56-9a36-2870b73579ca
-- title:
--   Global Theory: one le inv one sub inv sq
-- statement:
--   The Global Theory construction uses the one le inv one sub inv sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwo.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwo.lean#L20-L25

import Mathlib
import Definitions.hex_66.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowZetaTwoAddLeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.one_le_inv_one_sub_inv_sq {n : ℕ} (hn : 2 ≤ n) : 1 ≤ (1 - 1 / (n : ℝ) ^ 2)⁻¹ := by sorry
