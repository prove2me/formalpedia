-- Prove2me | Theorems.hex_e0.hex_66.Thm_PI_SwBig_GU_supp_M
-- name    : PI.SwBig.GU.supp_M
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:06.857292+00:00
-- url     : https://prove2.me/theorems/e066131a-f2c5-5410-845c-71d46a9312c3
-- title:
--   GU: supp M
-- statement:
--   The GU construction uses the supp M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L135-L140

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}

theorem PI.SwBig.GU.supp_M (f : Fin (2 * r + k + 1) → ℂ) : Supp (M k r f) (fun a b => a + b = 2 * r) := by sorry
