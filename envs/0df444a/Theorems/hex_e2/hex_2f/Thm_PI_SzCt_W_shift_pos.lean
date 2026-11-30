-- Prove2me | Theorems.hex_e2.hex_2f.Thm_PI_SzCt_W_shift_pos
-- name    : PI.SzCt.W.shift_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:07.418601+00:00
-- url     : https://prove2.me/theorems/e22fcc12-3302-5d28-ac22-1b78a1868cd9
-- title:
--   W: shift pos
-- statement:
--   The W construction uses the shift pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/BlockRowLe.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/BlockRowLe.lean#L21-L26

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.W

theorem PI.SzCt.W.shift_pos (D : D7) (j i : ℕ) (hi : i < D.R.N (j - 1)) :
    0 < (((D.R.N (j - 1) : ℝ) + D.R.N j - 1 - 2 * (i : ℝ)) / 2) := by sorry
