-- Prove2me | Theorems.hex_e6.hex_7c.Thm_PI_EntAtD_W_entAtD_of_core
-- name    : PI.EntAtD.W.entAtD_of_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:35.712715+00:00
-- url     : https://prove2.me/theorems/e67c389e-e19d-504c-abfa-6ee592c6da17
-- title:
--   W: ent At D of core
-- statement:
--   The W construction uses the ent At D of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/CardCellsEqSumRowLen.lean#L65-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/CardCellsEqSumRowLen.lean#L65-L87

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_82.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_CardCellsEqSumRowLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD Formalism.BasicNotions Formalism.MainNotions.G

theorem PI.EntAtD.W.entAtD_of_core (h : CoreBound) : PI.EntAtD.EntAtD := by sorry
