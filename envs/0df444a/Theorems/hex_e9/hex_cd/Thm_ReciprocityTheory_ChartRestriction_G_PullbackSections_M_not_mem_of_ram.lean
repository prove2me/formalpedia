-- Prove2me | Theorems.hex_e9.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_M_not_mem_of_ram
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.M_not_mem_of_ram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:08.870493+00:00
-- url     : https://prove2.me/theorems/e9cdca1f-04eb-41c9-8f3f-09fe0269edd9
-- title:
--   Pullback Sections: M not mem of ram
-- statement:
--   The Pullback Sections construction uses the M not mem of ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/IntegralValueOfChartValues.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/IntegralValueOfChartValues.lean#L50-L57

import Definitions.hex_38.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueBoundRamified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.M_not_mem_of_ram (D : D7) (T : Top D) (h : LawsP T) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (p : ℕ)
    (hp : p ∈ ({2, D.host.q, D.host.d} : Finset ℕ)) (hpl : (p : 𝓞 T.Q.c.F) ∈ la.asIdeal) :
    ((T.Q.l.M : ℕ) : 𝓞 T.Q.c.F) ∉ la.asIdeal := by sorry
