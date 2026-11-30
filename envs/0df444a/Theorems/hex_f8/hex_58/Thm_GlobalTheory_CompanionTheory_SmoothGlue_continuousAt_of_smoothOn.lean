-- Prove2me | Theorems.hex_f8.hex_58.Thm_GlobalTheory_CompanionTheory_SmoothGlue_continuousAt_of_smoothOn
-- name    : GlobalTheory.CompanionTheory.SmoothGlue.continuousAt_of_smoothOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:06:57.327219+00:00
-- url     : https://prove2.me/theorems/f85874bc-4504-55e1-be78-a83b519293af
-- title:
--   Smooth Glue: continuous At of smooth On
-- statement:
--   The Smooth Glue construction uses the continuous At of smooth On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothExtensionAcrossClosedDense.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothExtensionAcrossClosedDense.lean#L8-L25

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_03.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothExtensionAcrossClosedDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothGlue

theorem GlobalTheory.CompanionTheory.SmoothGlue.continuousAt_of_smoothOn {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {N : Set X} {E : X → ℝ} (hN : IsOpen N) (hS : A.SmoothOn N E) {p : X} (hp : p ∈ N) :
    ContinuousAt E p := by sorry
