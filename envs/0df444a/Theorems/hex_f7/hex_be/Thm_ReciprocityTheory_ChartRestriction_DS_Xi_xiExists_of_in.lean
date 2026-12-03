-- Prove2me | Theorems.hex_f7.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_xiExists_of_in
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.xiExists_of_in
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T15:10:03.837344+00:00
-- url     : https://prove2.me/theorems/f7be3693-0052-49cb-9835-197b97536bba
-- title:
--   Xi: xi Exists of in
-- statement:
--   The Xi construction uses the xi Exists of in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/XiExistsOfIn.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/XiExistsOfIn.lean#L13-L19

import Definitions.hex_d4.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_XiExists2
import Definitions.hex_dd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergHaarFactsHold
import Definitions.hex_53.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_XiIntStepOf
import Definitions.hex_64.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_TailFinOf
import Definitions.hex_02.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_FormulaFOf
import Definitions.hex_0c.hex_31.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_OsOf
import Definitions.hex_1d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_AStepSuccOf
import Definitions.hex_62.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_MeasurableHaarKernelTriple
import Definitions.hex_cd.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_BStepSuccOf
import Definitions.hex_5e.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_XiExistsOfIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi

theorem ReciprocityTheory.ChartRestriction.DS.Xi.xiExists_of_in (h : InductiveHeisenbergInputs) : Formalism.FourierDecayAlt.B.XiExists := by sorry
