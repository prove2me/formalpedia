-- Prove2me | solution 1 for Nonadditivity.SMRows.equationNine_current
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-03T18:11:26.906331+00:00
-- url     : https://prove2.me/submissions/1c96ee73-e255-4fbc-a53f-1afe18b716ee

import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
open Filter
open scoped Topology
namespace Nonadditivity.SMRows
private theorem bitConstants :
    (5.301 : ℝ) < 3.675 / Real.log 2 ∧ 0.000162 / Real.log 2 < 0.000234 ∧
    (1.696 : ℝ) < 1.175838 / Real.log 2 ∧ 1 / Real.log 2 < 1.443 := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> repeat' constructor
  all_goals linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9]
end Nonadditivity.SMRows
open Nonadditivity.SMRows
theorem solution (information : ℕ → ℝ)
    (upper : ∀ a > Real.logb 2 2.03, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop < 1.022 ∧ 1.696 < liminf information atTop := by
  have above : atTop.IsBoundedUnder (· ≤ ·) information := ⟨_, upper _ (lt_add_one _)⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) information := ⟨_, lower _ (sub_one_lt _)⟩
  have hi := (limsup_le_iff' below.isCoboundedUnder_le above).mpr upper
  have lo := (le_liminf_iff' above.isCoboundedUnder_ge below).mpr lower
  have rounding : Real.logb 2 2.03 < 1.022 := by
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),
      show (2.03:ℝ) = 2 * 1.015 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.015),
      Real.log_two_gt_d9]
  exact ⟨hi.trans_lt rounding, bitConstants.2.2.1.trans_le lo⟩
