-- Prove2me | Theorems.hex_f8.hex_10.Thm_PI_UConjT_blk_last_last
-- name    : PI.UConjT.blk_last_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:29:47.661857+00:00
-- url     : https://prove2.me/theorems/f810cd9d-09ac-5df4-a94d-f8c8562da471
-- title:
--   UConj T: blk last last
-- statement:
--   The UConj T construction uses the blk last last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryConjugation/SubmatrixMemUnitaryGroup.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryConjugation/SubmatrixMemUnitaryGroup.lean#L28-L30

import Mathlib
import Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UMultOne
import Definitions.hex_e0.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryConjugation_TransferStep
import Definitions.hex_e1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryConjugation_SubmatrixMemUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UConjT
open Matrix

theorem PI.UConjT.blk_last_last (n : ℕ) (h : Matrix (Fin n) (Fin n) ℂ) :
    PI.UMultOne.blk n h (Fin.last n) (Fin.last n) = 1 := by sorry
