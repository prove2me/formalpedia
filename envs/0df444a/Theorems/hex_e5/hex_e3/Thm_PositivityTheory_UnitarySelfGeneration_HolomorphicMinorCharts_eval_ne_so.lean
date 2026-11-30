-- Prove2me | Theorems.hex_e5.hex_e3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_eval_ne_so
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.eval_ne_so
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:35.017274+00:00
-- url     : https://prove2.me/theorems/e5e31488-f5f4-4f65-ae1f-1eaf9b7ca31d
-- title:
--   Holomorphic Minor Charts: eval ne so
-- statement:
--   The Holomorphic Minor Charts construction uses the eval ne so property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L90-L94

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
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
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.eval_ne_so {g : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a) {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    eval z (map (Int.castRingHom ℂ) g) = 0 ↔ eval z' (map (Int.castRingHom ℂ) g) = 0 := by sorry
