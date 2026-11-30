-- Prove2me | Theorems.hex_f4.hex_1b.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_compact_commensurated
-- name    : PI.UnitaryGroupMassFormula.AdIndexEq.compact_commensurated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:45:03.405458+00:00
-- url     : https://prove2.me/theorems/f41b4477-2198-5085-b90c-0f99a4ccb32e
-- title:
--   Ad Index Eq: compact commensurated
-- statement:
--   The Ad Index Eq construction uses the compact commensurated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicIndexEquality/CommensuratedOfIsOpenIsCompact.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicIndexEquality/CommensuratedOfIsOpenIsCompact.lean#L42-L43

import Definitions.hex_e4.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Commensurated
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_ed.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CommensuratedOfIsOpenIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open Formalism.MainNotions.S

theorem PI.UnitaryGroupMassFormula.AdIndexEq.compact_commensurated : KComm := by sorry
