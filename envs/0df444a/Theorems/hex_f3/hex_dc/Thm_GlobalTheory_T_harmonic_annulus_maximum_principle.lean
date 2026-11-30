-- Prove2me | Theorems.hex_f3.hex_dc.Thm_GlobalTheory_T_harmonic_annulus_maximum_principle
-- name    : GlobalTheory.T.harmonic_annulus_maximum_principle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:26:46.096918+00:00
-- url     : https://prove2.me/theorems/f3dcaa38-2597-5362-8a1e-1e78a49ff8f7
-- title:
--   T: harmonic annulus maximum principle
-- statement:
--   The T construction uses the harmonic annulus maximum principle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HarmonicAnnulusMaximumPrincipleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HarmonicAnnulusMaximumPrincipleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_77.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HarmonicAnnulusMaximumPrinciple
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_13.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HarmonicAnnulusMaximumPrincipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harmonic_annulus_maximum_principle : ∀ (h : ℂ → ℝ) (a b : ℝ), 0 < a → a < b → ContinuousOn h {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} → (∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → InnerProductSpace.HarmonicAt h z) → (∀ z : ℂ, (‖z‖ = a ∨ ‖z‖ = b) → h z ≤ 0) → ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → h z ≤ 0 := by sorry
