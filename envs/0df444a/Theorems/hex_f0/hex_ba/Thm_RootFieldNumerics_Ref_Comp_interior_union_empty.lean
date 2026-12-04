-- Prove2me | Theorems.hex_f0.hex_ba.Thm_RootFieldNumerics_Ref_Comp_interior_union_empty
-- name    : RootFieldNumerics.Ref.Comp.interior_union_empty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:08:55.960709+00:00
-- url     : https://prove2.me/theorems/f0ba4b3f-f3ac-5e65-a084-dfbd55a21b1f
-- title:
--   Comp: interior union empty
-- statement:
--   The Comp construction uses the interior union empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InteriorUnionEmpty.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InteriorUnionEmpty.lean#L46-L48

import Mathlib
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_56.hex_b7.Def_Development_WeilBound_CoreStatements_FlagImmersions_InteriorUnionEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref RootFieldNumerics.Ref.Comp
open ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.PB Topology Filter

theorem RootFieldNumerics.Ref.Comp.interior_union_empty {X : Type} [TopologicalSpace X] {S T : Set X} (hS : IsClosed S) (h1 : interior S = ∅)
    (h2 : interior T = ∅) : interior (S ∪ T) = ∅ := by sorry
