-- Prove2me | Theorems.hex_f5.hex_e0.Thm_GlobalTheory_Published_EssSquareIntegrableSegments_both_sides_ofChar
-- name    : GlobalTheory.Published.EssSquareIntegrableSegments.both_sides_ofChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:00.179149+00:00
-- url     : https://prove2.me/theorems/f5e0c434-ab6a-56db-9c15-dcf8c79bce0d
-- title:
--   Ess Square Integrable Segments: both sides of Char
-- statement:
--   The Ess Square Integrable Segments construction uses the both sides of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/EssSquareIntegrableSegments.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/EssSquareIntegrableSegments.lean#L37-L53

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.EssSquareIntegrableSegments
open MeasureTheory
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.Published.EssSquareIntegrableSegments.both_sides_ofChar (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    1 ≤ (IrrGL.ofChar χ hχ).1 ∧
      (∃ (ψ : kˣ →* ℂˣ) (hψ : IsSmoothChar ψ), IsSqIntCoeff ((IrrGL.ofChar χ hχ).tw ψ hψ).rep) ∧
        ∃ Δ : Segment k, IsLSeg Δ (IrrGL.ofChar χ hχ).rep := by sorry
