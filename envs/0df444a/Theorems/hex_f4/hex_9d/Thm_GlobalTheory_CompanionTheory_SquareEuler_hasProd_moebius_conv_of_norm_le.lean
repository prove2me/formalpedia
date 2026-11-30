-- Prove2me | Theorems.hex_f4.hex_9d.Thm_GlobalTheory_CompanionTheory_SquareEuler_hasProd_moebius_conv_of_norm_le
-- name    : GlobalTheory.CompanionTheory.SquareEuler.hasProd_moebius_conv_of_norm_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:17.242848+00:00
-- url     : https://prove2.me/theorems/f49d5147-81f1-5112-abfd-0730120c3217
-- title:
--   Square Euler: has Prod moebius conv of norm le
-- statement:
--   The Square Euler construction uses the has Prod moebius conv of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L117-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L117-L128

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

theorem GlobalTheory.CompanionTheory.SquareEuler.hasProd_moebius_conv_of_norm_le (hN1 : N 1 = 1)
    (hNmul : ∀ {m n : ℕ}, m.Coprime n → N (m * n) = N m * N n)
    (hNle : ∀ d : ℕ, d ≠ 0 → ‖N d‖ ≤ d) (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes =>
        (∑' j : ℕ, N ((p : ℕ) ^ j) * (c p * ((p : ℕ) : ℂ) ^ (-s)) ^ j) /
          (1 + c p * ((p : ℕ) : ℂ) ^ (-s)))
      (L (↗c * ((↗μ : ℕ → ℂ) ⍟ N)) s * L ↗(c ^ 2) (2 * s)) := by sorry
