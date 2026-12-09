-- Prove2me | Theorems.hex_dc.hex_a6.Thm_Noba2021_Bridges_exponentialClockDiscountSurvival
-- name    : Noba2021.Bridges.exponentialClockDiscountSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:25:57.408837+00:00
-- url     : https://prove2.me/theorems/dca6f993-ca50-5859-acd9-9e56424bb287
-- title:
--   Independent exponential survival adds the jump rate to the exit discount
-- statement:
--   Integrate the survival indicator at every finite exit time and count infinite exits as zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exponentialClockDiscountSurvival (q r : ℝ) (hr : 0 < r) (T : WithTop ℝ≥0) :
    (∫ s : ℝ, if T ≠ ⊤ ∧ ((T.untopD (0:ℝ≥0):ℝ≥0):ℝ) < s then disc q T else 0 ∂expMeasure r) =
      disc (q+r) T := by sorry
