-- Prove2me | Theorems.hex_e4.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_measurable_indicator
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.measurable_indicator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:39.086936+00:00
-- url     : https://prove2.me/theorems/e4cab3e9-db92-5d09-ac8c-cd159cbc9a20
-- title:
--   Meas Off: measurable indicator
-- statement:
--   The Meas Off construction uses the measurable indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean#L63-L68

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff

theorem GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.measurable_indicator {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) {g : X → ℝ} (hg : ContinuousOn g U) :
    Measurable (U.indicator g) := by sorry
