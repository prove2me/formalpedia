-- Prove2me | Theorems.hex_e6.hex_64.Thm_PI_CntNotIntW_normG_of_loc
-- name    : PI.CntNotIntW.normG_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:56.97641+00:00
-- url     : https://prove2.me/theorems/e664ed11-2714-5ae6-8a66-4443ca10a43d
-- title:
--   Cnt Not Int W: norm G of loc
-- statement:
--   The Cnt Not Int W construction uses the norm G of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NormGOfLocDiff.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NormGOfLocDiff.lean#L8-L8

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

theorem PI.CntNotIntW.normG_of_loc (hL : LocDiff) (hD : DiffG) : NormG := by sorry
