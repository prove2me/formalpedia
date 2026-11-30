-- Prove2me | Theorems.hex_db.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_muPolar_isHaar
-- name    : ReciprocityTheory.ChartRestriction.DS.muPolar_isHaar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:36.324135+00:00
-- url     : https://prove2.me/theorems/dbd0d895-02e4-51c6-aead-f00024440f3a
-- title:
--   DS: mu Polar is Haar
-- statement:
--   The DS construction uses the mu Polar is Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaar.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaar.lean#L16-L40

import Definitions.hex_c8.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarRight
import Definitions.hex_3a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarInv
import Definitions.hex_f6.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaarA
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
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
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.muPolar_isHaar (ε : Fin n → Bool) : (muPolar ε).IsHaarMeasure := by sorry
