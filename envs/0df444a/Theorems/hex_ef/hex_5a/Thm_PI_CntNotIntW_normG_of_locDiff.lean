-- Prove2me | Theorems.hex_ef.hex_5a.Thm_PI_CntNotIntW_normG_of_locDiff
-- name    : PI.CntNotIntW.normG_of_locDiff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:49.069507+00:00
-- url     : https://prove2.me/theorems/ef5a1812-aa80-5684-82e4-8d1cbf6d67d6
-- title:
--   Cnt Not Int W: norm G of loc Diff
-- statement:
--   The Cnt Not Int W construction uses the norm G of loc Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NormGOfLocDiff.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NormGOfLocDiff.lean#L10-L10

import Mathlib
import Definitions.hex_31.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGCong
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
import Definitions.hex_c0.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NormGOfLocDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.CntNotIntW

theorem PI.CntNotIntW.normG_of_locDiff (hL : LocDiff) : NormG := by sorry
