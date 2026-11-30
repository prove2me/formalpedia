-- Prove2me | Theorems.hex_de.hex_77.Thm_PI_PC_count_succ_le
-- name    : PI.PC.count_succ_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:49:59.310136+00:00
-- url     : https://prove2.me/theorems/de773cde-161d-5b59-bf53-ded012109ef7
-- title:
--   PC: count succ le
-- statement:
--   The PC construction uses the count succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChebyshevPrimeBounds/CountSuccLe.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChebyshevPrimeBounds/CountSuccLe.lean#L86-L91

import Mathlib
import Definitions.hex_da.hex_69.Def_Formalism_PeriodIntegrals_PrimeCount
import Definitions.hex_f1.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PrimeCountBoundOf
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_SmallLoop
import Definitions.hex_71.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_CountSuccLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PC
open Real

theorem PI.PC.count_succ_le (n : ℕ) : Nat.count Nat.Prime (n + 1) ≤ n := by sorry
