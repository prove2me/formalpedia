-- Prove2me | Theorems.hex_eb.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_exp_two_actR
-- name    : ReciprocityTheory.ChartRestriction.DS.JacB.exp_two_actR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:16.338829+00:00
-- url     : https://prove2.me/theorems/eb330330-dc33-5487-8815-96ecf633a7ed
-- title:
--   Jac B: exp two act R
-- statement:
--   The Jac B construction uses the exp two act R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L150-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L150-L164

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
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
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.JacB.exp_two_actR {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g)
    (z : PCoord ε → ℂ) :
    NormedSpace.exp ((2 : ℝ) • pmat (actR g z)) = gᴴ * NormedSpace.exp ((2 : ℝ) • pmat z) * g := by sorry
