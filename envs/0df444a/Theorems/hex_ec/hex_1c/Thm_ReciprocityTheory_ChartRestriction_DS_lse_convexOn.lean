-- Prove2me | Theorems.hex_ec.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_lse_convexOn
-- name    : ReciprocityTheory.ChartRestriction.DS.lse_convexOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:23.70028+00:00
-- url     : https://prove2.me/theorems/ec1c2eb4-b58d-5d32-8f2b-2f24096169b2
-- title:
--   DS: lse convex On
-- statement:
--   The DS construction uses the lse convex On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L27-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L27-L65

import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
import Definitions.hex_65.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LseConvexOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.ChartRestriction.DS.lse_convexOn (w y : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (∑ i, w i * Real.exp (t * y i))) := by sorry
