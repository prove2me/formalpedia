-- Prove2me | Theorems.hex_dc.hex_c7.Thm_GlobalTheory_CompanionTheory_LSeriesBound_lseriesSummable_twist_squares
-- name    : GlobalTheory.CompanionTheory.LSeriesBound.lseriesSummable_twist_squares
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:44.646854+00:00
-- url     : https://prove2.me/theorems/dcc741b0-15ae-446f-a4ff-82e971a40678
-- title:
--   LSeries Bound: lseries Summable twist squares
-- statement:
--   The LSeries Bound construction uses the lseries Summable twist squares property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableTwistedSquareCoefficients.lean#L5-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableTwistedSquareCoefficients.lean#L5-L43

import Mathlib
import Definitions.hex_36.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableTwistedSquareCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LSeriesBound

theorem GlobalTheory.CompanionTheory.LSeriesBound.lseriesSummable_twist_squares (M N k : ℕ) [NeZero M] (hM : N ∣ M)
    (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) (hk : 1 ≤ k)
    (hb : ∀ n : ℕ, Nat.Coprime n N → ‖a (n ^ 2)‖ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (k - 1))
    (s : ℂ) (hs : 2 < s.re) :
    LSeriesSummable (fun n : ℕ => DirichletCharacter.changeLevel hM χ⁻¹ (n : ZMod M) * a (n ^ 2))
      (s + k - 1) := by sorry
