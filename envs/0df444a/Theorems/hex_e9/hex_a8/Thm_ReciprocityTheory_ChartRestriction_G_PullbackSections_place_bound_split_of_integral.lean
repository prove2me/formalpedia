-- Prove2me | Theorems.hex_e9.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_place_bound_split_of_integral
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.place_bound_split_of_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:37.852513+00:00
-- url     : https://prove2.me/theorems/e9a876ee-cd15-5d84-b7de-be5f063fb19b
-- title:
--   Pullback Sections: place bound split of integral
-- statement:
--   The Pullback Sections construction uses the place bound split of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundSplitOfIntegral.lean#L96-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundSplitOfIntegral.lean#L96-L123

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_68.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundSplitOfIntegral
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.place_bound_split_of_integral (hI : NnIntCSt) : PlaceBoundSplitPrime := by sorry
