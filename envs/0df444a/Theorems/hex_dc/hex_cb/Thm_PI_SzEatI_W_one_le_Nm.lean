-- Prove2me | Theorems.hex_dc.hex_cb.Thm_PI_SzEatI_W_one_le_Nm
-- name    : PI.SzEatI.W.one_le_Nm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:53:34.180754+00:00
-- url     : https://prove2.me/theorems/dccb19ae-a5ae-5c9e-bdc6-57db574035af
-- title:
--   W: one le Nm
-- statement:
--   The W construction uses the one le Nm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L43-L49

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7}

theorem PI.SzEatI.W.one_le_Nm : (1 : ℝ) ≤ Nm D := by sorry
