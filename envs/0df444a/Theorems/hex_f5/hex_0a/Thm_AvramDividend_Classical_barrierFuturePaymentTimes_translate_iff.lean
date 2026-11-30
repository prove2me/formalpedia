-- Prove2me | Theorems.hex_f5.hex_0a.Thm_AvramDividend_Classical_barrierFuturePaymentTimes_translate_iff
-- name    : AvramDividend.Classical.barrierFuturePaymentTimes_translate_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-27T17:41:37.756855+00:00
-- url     : https://prove2.me/theorems/f50ad58c-aa9c-46d8-af01-667a40cf4f1e
-- title:
--   AvramDividend.Classical.barrierFuturePaymentTimes_translate_iff
-- statement:
--   Automatically extracted helper theorem AvramDividend.Classical.barrierFuturePaymentTimes_translate_iff from oversized parent candidate fcf98695524a14362cf237ed3c29b7b2eaafbdd6d99f2ab37359f5ac0a5c4003.
-- source:
--   candidate-decomposition:8fc83520-78bb-4a8c-a394-12b04a096b66:fcf98695524a14362cf237ed3c29b7b2eaafbdd6d99f2ab37359f5ac0a5c4003

import Mathlib
import Theorems.hex_c2.hex_06.Thm_AvramDividend_Classical_levyPath_bddAbove_Icc
import Theorems.hex_60.hex_9e.Thm_AvramDividend_Classical_barrierStrategy_ruinTime_post_firstUpcrossing_add_shifted_badClock
import Theorems.hex_a4.hex_f9.Thm_AvramDividend_Classical_shiftedSup_dividendMeasure_zero_nonpositive_of_levy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_f4.hex_c6.Thm_AvramDividend_Classical_levy_finiteStopping_killedDiscount_futureReward_factor_rightCont
import Theorems.hex_72.hex_23.Thm_AvramDividend_Classical_levy_finiteStopping_stoppedFuturePath_measurable
import Theorems.hex_23.hex_72.Thm_AvramDividend_Classical_firstBadClock_shift_of_no_early_breach
import Theorems.hex_a7.hex_a9.Thm_AvramDividend_Classical_riskProcess_post_firstUpcrossing_ruin_iff
import Theorems.hex_88.hex_10.Thm_AvramDividend_Classical_dividendValue_barrierStrategy_expected_shifted_stoppedReward
open MeasureTheory Set
open scoped NNReal ENNReal

namespace AvramDividend.Classical
theorem barrierFuturePaymentTimes_translate_iff
    (u : ℝ≥0) (σ : ℝ≥0∞) (t : ℝ) (ht : 0 < t) :
    t ∈ paymentTimes σ ↔
      (u : ℝ) + t ∈ paymentTimes ((u : ℝ≥0∞) + σ) := by sorry
end AvramDividend.Classical
