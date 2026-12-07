-- Prove2me | Theorems.hex_fd.hex_1f.Thm_GlobalTheory_CompanionTheory_SecToC_rt_uniform
-- name    : GlobalTheory.CompanionTheory.SecToC.rt_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:25.803914+00:00
-- url     : https://prove2.me/theorems/fd1f429a-6170-530c-877e-451cd2f4bd0c
-- title:
--   Sec To C: rt uniform
-- statement:
--   The Sec To C construction uses the rt uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L208-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L208-L243

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.rt_uniform : ∀ (N M : ℕ) (Ψ : Ad3.K.LC.Sw), ∃ B : ℝ, ∀ o ∈ Ad3.K.U3,
    ContDiff ℝ (⊤ : ℕ∞) (Ad3.K.LC.B.rt o (Ψ : Ad3.K.LC.B.E5 → ℂ)) ∧
    ∀ n ≤ N, ∀ X : Ad3.K.LC.B.E5,
      (1 + ‖X‖) ^ M * ‖iteratedFDeriv ℝ n (Ad3.K.LC.B.rt o (Ψ : Ad3.K.LC.B.E5 → ℂ)) X‖ ≤ B := by sorry
