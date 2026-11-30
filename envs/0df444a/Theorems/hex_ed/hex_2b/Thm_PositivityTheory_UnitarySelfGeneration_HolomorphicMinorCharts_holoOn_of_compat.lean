-- Prove2me | Theorems.hex_ed.hex_2b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holoOn_of_compat
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holoOn_of_compat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:14:57.332388+00:00
-- url     : https://prove2.me/theorems/ed2b04ea-3d3e-4b13-bc5d-6f1d7aad3203
-- title:
--   Holomorphic Minor Charts: holo On of compat
-- statement:
--   The Holomorphic Minor Charts construction uses the holo On of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L37-L40

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holoOn_of_compat {A : FinHolAtlas e X} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ)
    {U : Set X} (hU : U ⊆ ψ.source) {G : (Fin e → ℂ) → ℂ} (hG : ∀ x ∈ U, AnalyticAt ℂ G (ψ x)) :
    A.HoloOn U (fun x => G (ψ x)) := by sorry
