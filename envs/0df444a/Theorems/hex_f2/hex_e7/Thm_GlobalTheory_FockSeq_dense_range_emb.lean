-- Prove2me | Theorems.hex_f2.hex_e7.Thm_GlobalTheory_FockSeq_dense_range_emb
-- name    : GlobalTheory.FockSeq.dense_range_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:28:40.870025+00:00
-- url     : https://prove2.me/theorems/f2e7ca30-2e5b-5fb1-9d4b-9620ef76352c
-- title:
--   Fock Seq: dense range emb
-- statement:
--   The Fock Seq construction uses the dense range emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L68-L76

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
variable [DecidableEq σ]

theorem GlobalTheory.FockSeq.dense_range_emb : Dense (Set.range (emb σ)) := by sorry
