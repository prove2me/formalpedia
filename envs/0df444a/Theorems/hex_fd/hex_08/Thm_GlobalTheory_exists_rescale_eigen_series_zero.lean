-- Prove2me | Theorems.hex_fd.hex_08.Thm_GlobalTheory_exists_rescale_eigen_series_zero
-- name    : GlobalTheory.exists_rescale_eigen_series_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:09.127316+00:00
-- url     : https://prove2.me/theorems/fd08c08c-0f20-4b8c-b1db-d8cb9e2e72eb
-- title:
--   Global Theory: exists rescale eigen series zero
-- statement:
--   The Global Theory construction uses the exists rescale eigen series zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRescaleEigenSeriesZero.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRescaleEigenSeriesZero.lean#L18-L47

import Mathlib
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory

theorem GlobalTheory.exists_rescale_eigen_series_zero {F : Type} [Field F] (p : F⟦X⟧) (χ u : F)
    (hp : constantCoeff p ≠ 0) (hu : u ≠ 0) (hχ : ∀ k : ℕ, 0 < k → χ ^ k ≠ 1) :
    ∃ h : F⟦X⟧, constantCoeff h = 1 ∧
      C u * rescale χ h - h = C ((u - 1) / constantCoeff p) * (p * h) := by sorry
