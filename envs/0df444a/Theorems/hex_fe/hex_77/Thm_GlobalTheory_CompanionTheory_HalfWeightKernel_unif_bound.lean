-- Prove2me | Theorems.hex_fe.hex_77.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_unif_bound
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.unif_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:10.361377+00:00
-- url     : https://prove2.me/theorems/fe77fed8-c61c-57d7-8a8f-295e25909899
-- title:
--   Half Weight Kernel: unif bound
-- statement:
--   The Half Weight Kernel construction uses the unif bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L103-L119

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.unif_bound {σ : ℝ} (hσ : 1 < σ) {y : ℝ} (hy : 0 < y) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ j : ℤ,
      (y ^ 2 + (r - j) ^ 2) ^ (-σ / 2) ≤ g j := by sorry
