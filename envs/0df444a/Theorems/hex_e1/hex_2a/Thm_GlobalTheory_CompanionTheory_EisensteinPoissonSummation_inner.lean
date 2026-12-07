-- Prove2me | Theorems.hex_e1.hex_2a.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_inner
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.inner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:47.494293+00:00
-- url     : https://prove2.me/theorems/e12a2f1d-dc5a-5963-8bb3-8a768fb48e79
-- title:
--   Eisenstein Poisson Summation: inner
-- statement:
--   The Eisenstein Poisson Summation construction uses the inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L160-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L160-L251

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.inner (K : ℝ → ℂ) (Ph : ℤ → ℂ) (Y : ℂ) (C x : ℝ)
    (h1 : ∀ t : ℝ, (Summable fun j : ℤ => ‖K (t - j)‖) ∧ ∑' j : ℤ, ‖K (t - j)‖ ≤ C)
    (h2 : Summable fun n : ℤ => ‖Ph n‖)
    (h3 : ∀ t : ℝ, ∑' j : ℤ, K (t - j) = ∑' n : ℤ, Y * Ph n * ee (n * t))
    (d : ℕ) (hd : 0 < d) :
    (Summable fun c' : ℤ => ‖if IsCoprime c' (d : ℤ) then GS c' d * K (x - c' / d) else 0‖) ∧
    (∑' c' : ℤ, ‖if IsCoprime c' (d : ℤ) then GS c' d * K (x - c' / d) else 0‖ ≤ (d : ℝ) ^ 2 * C) ∧
    ∑' c' : ℤ, (if IsCoprime c' (d : ℤ) then GS c' d * K (x - c' / d) else 0) =
      ∑' n : ℤ, RR n d * (Y * Ph n * ee (n * x)) := by sorry
