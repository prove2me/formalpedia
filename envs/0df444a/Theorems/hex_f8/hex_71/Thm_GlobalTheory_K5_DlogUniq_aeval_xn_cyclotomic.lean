-- Prove2me | Theorems.hex_f8.hex_71.Thm_GlobalTheory_K5_DlogUniq_aeval_xn_cyclotomic
-- name    : GlobalTheory.K5.DlogUniq.aeval_xn_cyclotomic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:43:16.721373+00:00
-- url     : https://prove2.me/theorems/f8712abd-407f-43ac-b1eb-a9bbf7d43017
-- title:
--   Dlog Uniq: aeval xn cyclotomic
-- statement:
--   The Dlog Uniq construction uses the aeval xn cyclotomic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivativeCyclotomicMul.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivativeCyclotomicMul.lean#L127-L129

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial TrivSqZeroExt
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogUniq
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.DlogUniq.aeval_xn_cyclotomic (n : ℕ) : aeval (xn p n) (cyclotomic (p ^ n) (O0 p)) = 0 := by sorry
