-- Prove2me | Theorems.hex_fb.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_dk_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.dk_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:58.495708+00:00
-- url     : https://prove2.me/theorems/fb7c0975-6632-55a7-b37c-46e12526a549
-- title:
--   Compact Haar Probability: dk inv
-- statement:
--   The Compact Haar Probability construction uses the dk inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L52-L54

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.dk_inv (ε : Fin n → Bool) : Measure.map (fun x : KG ε => x⁻¹) (dk ε) = dk ε := by sorry
