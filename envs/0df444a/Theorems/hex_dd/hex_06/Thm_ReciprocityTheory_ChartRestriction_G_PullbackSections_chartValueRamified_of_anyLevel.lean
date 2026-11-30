-- Prove2me | Theorems.hex_dd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_chartValueRamified_of_anyLevel
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.chartValueRamified_of_anyLevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:38:01.350734+00:00
-- url     : https://prove2.me/theorems/dd06ed3a-9d00-548c-9a18-314d06be444c
-- title:
--   Pullback Sections: chart Value Ramified of any Level
-- statement:
--   The Pullback Sections construction uses the chart Value Ramified of any Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L102-L104

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.chartValueRamified_of_anyLevel (hG : ChartValueRamifiedAnyLevel) : ChartValueBoundRamified := by sorry
