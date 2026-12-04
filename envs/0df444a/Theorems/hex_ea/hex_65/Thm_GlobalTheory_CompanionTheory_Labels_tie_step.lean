-- Prove2me | Theorems.hex_ea.hex_65.Thm_GlobalTheory_CompanionTheory_Labels_tie_step
-- name    : GlobalTheory.CompanionTheory.Labels.tie_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:02:18.559463+00:00
-- url     : https://prove2.me/theorems/ea65a3ed-da87-5d20-8777-3535af42afd3
-- title:
--   Labels: tie step
-- statement:
--   The Labels construction uses the tie step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L12-L27

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_44.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LabelTracking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Labels
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec.J
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Labels.tie_step {χ₀ χ : Fin n → ℂ} {t : Fin n}
    (hT : ∀ r s, r ≠ s → χ r = χ s → χ r = χ₀ r ∧ χ s = χ₀ s) (hg : ∀ r, χ r ≠ χ t + 1) :
    ∀ r s, r ≠ s → (χ + Pi.single t 1 : Fin n → ℂ) r = (χ + Pi.single t 1 : Fin n → ℂ) s →
      (χ + Pi.single t 1 : Fin n → ℂ) r = χ₀ r ∧ (χ + Pi.single t 1 : Fin n → ℂ) s = χ₀ s := by sorry
