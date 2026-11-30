-- Prove2me | Theorems.hex_e9.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_card_Qp
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.card_Qp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:55:45.972218+00:00
-- url     : https://prove2.me/theorems/e9429ab4-7539-531b-97f0-c6f7bc077ef0
-- title:
--   Omega PQAux: card Qp
-- statement:
--   The Omega PQAux construction uses the card Qp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L96-L97

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.card_Qp (ε : Fin n → Bool) : Fintype.card (Qp ε) = n * (n - 1) / 2 := by sorry
