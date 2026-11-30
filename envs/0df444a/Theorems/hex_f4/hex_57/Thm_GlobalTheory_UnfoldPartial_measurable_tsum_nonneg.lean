-- Prove2me | Theorems.hex_f4.hex_57.Thm_GlobalTheory_UnfoldPartial_measurable_tsum_nonneg
-- name    : GlobalTheory.UnfoldPartial.measurable_tsum_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:12:42.46034+00:00
-- url     : https://prove2.me/theorems/f457ad7f-4332-5f0d-876f-9f38743a807d
-- title:
--   Unfold Partial: measurable tsum nonneg
-- statement:
--   The Unfold Partial construction uses the measurable tsum nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableTsumComplex.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableTsumComplex.lean#L14-L22

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnfoldPartial
open Filter Set GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.DefDoubling
open scoped ENNReal

theorem GlobalTheory.UnfoldPartial.measurable_tsum_nonneg {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {p : ι → X → ℝ} (hc : ∀ i, Continuous (p i)) (h0 : ∀ i x, 0 ≤ p i x)
    (hs : ∀ x, Summable fun i => p i x) : Measurable fun x => ∑' i, p i x := by sorry
