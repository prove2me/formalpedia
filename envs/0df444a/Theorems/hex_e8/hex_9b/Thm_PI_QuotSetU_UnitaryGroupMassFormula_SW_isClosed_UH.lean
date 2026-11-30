-- Prove2me | Theorems.hex_e8.hex_9b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_isClosed_UH
-- name    : PI.QuotSetU.UnitaryGroupMassFormula.SW.isClosed_UH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:20:21.792901+00:00
-- url     : https://prove2.me/theorems/e89b2022-606b-5020-bfdb-c01acb7347d9
-- title:
--   SW: is Closed UH
-- statement:
--   The SW construction uses the is Closed UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryQuotientCompactness/IsClosedS.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryQuotientCompactness/IsClosedS.lean#L13-L16

import Definitions.hex_bd.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnipotentRadicalContracting
import Definitions.hex_cb.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_IsClosedS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
open PI PI.QuotSetU
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}

theorem PI.QuotSetU.UnitaryGroupMassFormula.SW.isClosed_UH : IsClosed (UH (Hpk k r)) := by sorry
