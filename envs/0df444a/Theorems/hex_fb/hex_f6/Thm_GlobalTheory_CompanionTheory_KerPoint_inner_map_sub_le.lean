-- Prove2me | Theorems.hex_fb.hex_f6.Thm_GlobalTheory_CompanionTheory_KerPoint_inner_map_sub_le
-- name    : GlobalTheory.CompanionTheory.KerPoint.inner_map_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T11:51:03.472116+00:00
-- url     : https://prove2.me/theorems/fbf613e0-6bbc-4461-8cd1-b6b946d9870a
-- title:
--   Ker Point: inner map sub le
-- statement:
--   The Ker Point construction uses the inner map sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLeSmall.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLeSmall.lean#L30-L55

import Mathlib
import Definitions.hex_47.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_VecClose
import Definitions.hex_33.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfLeSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerPoint

theorem GlobalTheory.CompanionTheory.KerPoint.inner_map_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →L[ℂ] H)
    (a b k₁ k₂ : H) (δ : ℝ) (ha : ‖a - k₁‖ ≤ δ) (hb : ‖b - k₂‖ ≤ δ) :
    ‖inner ℂ a (U b) - inner ℂ k₁ (U k₂)‖ ≤ ‖U‖ * δ * (‖k₂‖ + δ) + ‖k₁‖ * ‖U‖ * δ := by sorry
