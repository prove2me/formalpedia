-- Prove2me | Theorems.hex_e5.hex_24.Thm_Sublemma_MSE_mse_1697145
-- name    : Sublemma.MSE.mse_1697145
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.054281+00:00
-- url     : https://prove2.me/theorems/e5244375-c433-5879-91bd-febf80dc9605
-- title:
--   An infinite progression of Sierpiński numbers in base two
-- statement:
--   # An infinite progression of Sierpiński numbers in base two
--
--   Source: https://math.stackexchange.com/questions/1697145
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   The question discusses covering systems for k·a^n+1 and the existence of
--   infinitely many k with no prime terms. We formalize a base-two progression
--   of such odd k. Every term has a proper divisor from a fixed list of seven
--   primes, using a common period of 36 for the power residues.
-- source:
--   https://math.stackexchange.com/questions/1697145

import Mathlib
import Definitions.hex_aa.hex_db.Def_Sublemma_Rem_mse_1697145

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_1697145 : ∀ j : ℕ,
    Odd (coefficient j) ∧ ∀ n : ℕ, ¬ (coefficient j * 2^n + 1).Prime := by sorry
end Sublemma.MSE
