-- Prove2me | Theorems.hex_fd.hex_b2.Thm_GlobalTheory_T_dual_lie_exists_additive_eval_mod_prime_pow
-- name    : GlobalTheory.T.dual_lie_exists_additive_eval_mod_prime_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:27:06.928581+00:00
-- url     : https://prove2.me/theorems/fdb236a4-90cf-5999-a6fd-f491c954ec0a
-- title:
--   T: dual lie exists additive eval mod prime pow
-- statement:
--   The T construction uses the dual lie exists additive eval mod prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLieExistsAdditiveEvalModPrimePowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLieExistsAdditiveEvalModPrimePowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLieExistsAdditiveEvalModPrimePow
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLieExistsAdditiveEvalModPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_lie_exists_additive_eval_mod_prime_pow : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (l : G.dual.Lie) (n : ℕ), ∃ (b : G.A n) (z : G.A n ⊗[O] G.A n), cobOne O (G.A n) b = (p : O) ^ n • z ∧ ∀ (w : G.dual.omega) (φ : CartierDual O (G.A n)), dUnit O φ = w.1 n → (p : O) ^ n ∣ l w - φ b := by sorry
