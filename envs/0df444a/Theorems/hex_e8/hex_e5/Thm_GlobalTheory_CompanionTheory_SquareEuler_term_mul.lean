-- Prove2me | Theorems.hex_e8.hex_e5.Thm_GlobalTheory_CompanionTheory_SquareEuler_term_mul
-- name    : GlobalTheory.CompanionTheory.SquareEuler.term_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:11.04401+00:00
-- url     : https://prove2.me/theorems/e8e53d2d-9fa1-48d6-91a3-c54b279f6145
-- title:
--   Square Euler: term mul
-- statement:
--   The Square Euler construction uses the term mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L34-L46

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareEuler
variable {M : ℕ} (c : DirichletCharacter ℂ M) {N : ℕ → ℂ} {s : ℂ}

theorem GlobalTheory.CompanionTheory.SquareEuler.term_mul (hNmul : ∀ {m n : ℕ}, m.Coprime n → N (m * n) = N m * N n)
    {m n : ℕ} (h : m.Coprime n) :
    LSeries.term (↗c * N) s (m * n) =
      LSeries.term (↗c * N) s m * LSeries.term (↗c * N) s n := by sorry
