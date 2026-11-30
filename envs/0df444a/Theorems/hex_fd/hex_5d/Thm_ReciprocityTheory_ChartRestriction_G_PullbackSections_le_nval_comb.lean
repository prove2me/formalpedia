-- Prove2me | Theorems.hex_fd.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_le_nval_comb
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.le_nval_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:35:17.832629+00:00
-- url     : https://prove2.me/theorems/fd5d7697-944b-58c8-9a02-878262b6272c
-- title:
--   Pullback Sections: le nval comb
-- statement:
--   The Pullback Sections construction uses the le nval comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L136-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L136-L159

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
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.le_nval_comb (e : ℕ) {ι : Type} [Fintype ι] (cf S : ι → K') (r : EReal) (hc : ∀ i, 0 ≤ nval V e (cf i))
    (hS : ∀ i, r ≤ nval V e (S i)) : r ≤ nval V e (∑ i, cf i * S i) := by sorry
