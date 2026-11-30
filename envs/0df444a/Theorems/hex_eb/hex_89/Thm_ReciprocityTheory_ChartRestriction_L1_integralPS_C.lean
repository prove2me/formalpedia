-- Prove2me | Theorems.hex_eb.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_integralPS_C
-- name    : ReciprocityTheory.ChartRestriction.L1.integralPS_C
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:45:03.863729+00:00
-- url     : https://prove2.me/theorems/eb89e467-3517-4b70-98d4-c8622e8d1b93
-- title:
--   L1: integral PS C
-- statement:
--   The L1 construction uses the integral PS C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgBasic.lean#L141-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgBasic.lean#L141-L142

import Mathlib
import Definitions.hex_eb.hex_0c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgDefs
import Definitions.hex_f4.hex_dc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem ReciprocityTheory.ChartRestriction.L1.integralPS_C {c : K} (hc : ‖c‖ ≤ 1) : IntegralPS (C c : PowerSeries K) := by sorry
