-- Prove2me | Theorems.hex_fb.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_N_bce3a013a499
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_N_bce3a013a499
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:12:59.194046+00:00
-- url     : https://prove2.me/theorems/fbd1cbda-02ea-53a5-9963-e9401a4d0d2b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum block Map C N bce3a013a499: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum block Map C N bce3a013a499
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum block Map C N bce3a013a499 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum block Map C N bce3a013a499 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageDatum.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageDatum.lean#L59-L69

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_be.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
variable {r : ℕ} {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ}
  {N : Matrix (ι k₀) (Ix (Fin r)) ℤ} {x : Ix (Fin r) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_N_bce3a013a499 (hB : IsBlockImage y k₀ M N x) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y))
    (i : ι k₀) : ∑ j, (N i j : ℂ) * blockMapC k₀ M z j = z ⟨k₀, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageDatum».«blockMapC_N» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_N_bce3a013a499
