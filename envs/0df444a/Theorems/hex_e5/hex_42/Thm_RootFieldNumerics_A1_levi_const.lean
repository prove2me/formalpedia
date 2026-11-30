-- Prove2me | Theorems.hex_e5.hex_42.Thm_RootFieldNumerics_A1_levi_const
-- name    : RootFieldNumerics.A1.levi_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:26:09.378741+00:00
-- url     : https://prove2.me/theorems/e542a7c6-ee5f-4ac2-9480-423faf52b78d
-- title:
--   A1: levi const
-- statement:
--   The A1 construction uses the levi const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IsPotentialSumPot.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IsPotentialSumPot.lean#L68-L69

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem RootFieldNumerics.A1.levi_const {ι : Type} [Fintype ι] (a : ℝ) (z w : ι → ℂ) : levi (fun _ => a) z w = 0 := by sorry
