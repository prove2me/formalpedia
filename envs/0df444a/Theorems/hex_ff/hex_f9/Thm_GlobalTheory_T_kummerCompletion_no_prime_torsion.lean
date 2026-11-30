-- Prove2me | Theorems.hex_ff.hex_f9.Thm_GlobalTheory_T_kummerCompletion_no_prime_torsion
-- name    : GlobalTheory.T.kummerCompletion_no_prime_torsion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:35:59.922432+00:00
-- url     : https://prove2.me/theorems/fff96093-7873-561e-8e15-b22a906de214
-- title:
--   T: kummer Completion no prime torsion
-- statement:
--   The T construction uses the kummer Completion no prime torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCompletionNoPrimeTorsionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCompletionNoPrimeTorsionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsion
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummerCompletion_no_prime_torsion : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (x : X.Khat l), (l : ℤ_[l]) • x = 0 → x = 0 := by sorry
