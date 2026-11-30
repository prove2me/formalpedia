-- Prove2me | Theorems.hex_ff.hex_2d.Thm_PI_FockOneDegW_HwC_fw_shift
-- name    : PI.FockOneDegW.HwC.fw_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:30:38.783841+00:00
-- url     : https://prove2.me/theorems/ff2d7b9e-4102-4c41-b0b8-56faa437ef4d
-- title:
--   Hw C: fw shift
-- statement:
--   The Hw C construction uses the fw shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/HighestWeightExists.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/HighestWeightExists.lean#L90-L95

import Definitions.hex_25.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_CoeffXMulPderivSelf
import Definitions.hex_b1.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_HighestWeightExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FockOneDegW PI.FockOneDegW.HwC

theorem PI.FockOneDegW.HwC.fw_shift {p q : ℕ} (ν : Ix p q → ℚ) (a b : Ix p q) :
    fw (fun c => ν c + (if a = c then 1 else 0) - (if b = c then 1 else 0)) =
      fw ν + tw a - tw b := by sorry
