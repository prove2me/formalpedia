-- Prove2me | Theorems.hex_f3.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_GroupMatrixMembership_GV_inv_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership.GV_inv_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:24:26.049089+00:00
-- url     : https://prove2.me/theorems/f3054e71-543e-52f7-9281-f505a14d6746
-- title:
--   Group Matrix Membership: GV inv mem
-- statement:
--   The Group Matrix Membership construction uses the GV inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HsInnerSmulRight.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HsInnerSmulRight.lean#L89-L96

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.GroupMatrixMembership.GV_inv_mem {g : Mat k r} (hg : g ∈ GV k r) : g⁻¹ ∈ GV k r := by sorry
