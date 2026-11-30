-- Prove2me | Theorems.hex_fb.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_dpb_theta_ad
-- name    : ReciprocityTheory.ChartRestriction.DS.dpb_theta_ad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:56:38.201399+00:00
-- url     : https://prove2.me/theorems/fb795e98-c1b9-5a2d-850d-a3fe46646fdd
-- title:
--   DS: dpb theta ad
-- statement:
--   The DS construction uses the dpb theta ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbC.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbC.lean#L105-L113

import Definitions.hex_cf.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbA
import Definitions.hex_52.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbB
import Definitions.hex_29.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.dpb_theta_ad {J Y : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J = 1) (hY : J * Y * J = -Y)
    (W : Matrix (Fin n) (Fin n) ℂ) : J * (Y * W - W * Y) * J = -(Y * (J * W * J) - (J * W * J) * Y) := by sorry
