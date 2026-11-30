-- Prove2me | Theorems.hex_de.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_inG_casGen
-- name    : ReciprocityTheory.ChartRestriction.DS.SmDerA.inG_casGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:18:33.744643+00:00
-- url     : https://prove2.me/theorems/de85390b-5386-514b-8a03-91a75aeb4494
-- title:
--   Sm Der A: in G cas Gen
-- statement:
--   The Sm Der A construction uses the in G cas Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L383-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L383-L393

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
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
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.SmDerA.inG_casGen (ε : Fin n → Bool) (p : Fin n × Fin n) : inG ε (casGen ε p) := by sorry
