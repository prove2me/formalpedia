-- Prove2me | Theorems.hex_de.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Small_shiftH_props
-- name    : GlobalTheory.CompanionTheory.Ar.Small.shiftH_props
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:34:52.844135+00:00
-- url     : https://prove2.me/theorems/dee19785-71be-4265-b065-e37ff6c0fe76
-- title:
--   Small: shift H props
-- statement:
--   The Small construction uses the shift H props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HermitianLineShiftProperties.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HermitianLineShiftProperties.lean#L9-L10

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_c7.hex_3d.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_HermitianLineShiftProperties
import Definitions.hex_db.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianLineShiftProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.shiftH_props : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (A : HermLine ι) (t Λ : ℝ), (IsSmoothHerm A → IsSmoothHerm (shiftH A t)) ∧ (IsNefH P A → IsNefH P (shiftH A t)) ∧ (IsGenH P A Λ → IsGenH P (shiftH A t) (Λ * Real.exp (-t))) := by sorry
