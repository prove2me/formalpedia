-- Prove2me | Theorems.hex_dd.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_finrank_gradedPiece_476150307c41
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_finrank_gradedPiece_476150307c41
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:02.432986+00:00
-- url     : https://prove2.me/theorems/dd7b5906-93f1-54a6-b2dc-40e753a11b02
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span finrank graded Piece 476150307c41: P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span finrank graded Piece 4761
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span finrank graded Piece 476150307c41 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span finrank graded Piece 476150307c41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L132-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L132-L149

import Mathlib
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.HilbFnValueSpan
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_finrank_gradedPiece_476150307c41 (y : (Σ k, ι k) → Ω) (a : K → ℕ) :
    Module.finrank ℚ (NumbersDVR.gradedPiece
        ((mCoordIdeal y).map (MvPolynomial.map (Int.castRingHom ℚ))) a) =
      Module.finrank ℚ (valueSpan y a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HilbFnValueSpan».«finrank_gradedPiece» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_finrank_gradedPiece_476150307c41
