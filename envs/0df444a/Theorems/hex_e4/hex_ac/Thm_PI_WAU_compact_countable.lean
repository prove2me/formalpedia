-- Prove2me | Theorems.hex_e4.hex_ac.Thm_PI_WAU_compact_countable
-- name    : PI.WAU.compact_countable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T13:09:25.789421+00:00
-- url     : https://prove2.me/theorems/e4acb8d7-9518-4926-bd1d-e20128aeee79
-- title:
--   WAU: compact countable
-- statement:
--   The WAU construction uses the compact countable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnimodularity/ConstructionB.lean#L134-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnimodularity/ConstructionB.lean#L134-L146

import Definitions.hex_d3.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_KCountable
import Definitions.hex_27.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatVec
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WAU
open PI.WAU.B

theorem PI.WAU.compact_countable : KCountable := by sorry
