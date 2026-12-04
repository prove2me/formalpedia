-- Prove2me | solution 1 for MetricVoting.Proposed.privacyLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @ssakaue
-- created : 2026-12-04T07:31:40.128482+00:00
-- url     : https://prove2.me/submissions/1a7b5d98-854a-4718-8cbf-eb7f25c588f2

import Definitions.hex_b7.hex_34.Def_MetricVoting_CameraReady_Lower_Common
import Definitions.hex_02.hex_3d.Def_MetricVoting_CameraReady_Lower_PrivacyRate
import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

set_option autoImplicit false

namespace MetricVoting.Proposed

open CameraReady.Lower

universe v

noncomputable section



end

end MetricVoting.Proposed

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v

open MetricVoting.CameraReady.Lower

theorem solution : PrivacyLowerBound.{v} := by
  intro α hα hα₂
  let a := max 2 ⌈16 / α⌉₊
  have ha : 1 < a := by dsimp [a]; omega
  have hbase : 16 ≤ α * (a : ℝ) := by
    have hle : 16 / α ≤ (a : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈16 / α⌉₊)
    rw [mul_comm]
    exact (div_le_iff₀ hα).mp hle
  refine ⟨privacyRateConstant a, a ^ a, a, privacyRateConstant_pos ha, ?_⟩
  intro C _ _ hm G hG n hn hna
  letI : NeZero n := ⟨hn.ne'⟩
  apply (winnerDP_delta_lower_iff_epsilon_lower G n hn _ _).2
  intro ε hdp
  apply privacy_rate_of_group_bounds ha hm hna hbase hdp.1
  intro q s b hq hqn hs hsm hb
  apply group_bound G hα₂ (hG (Fin n)) hq hqn hs hsm hb (pow_nonneg (Real.exp_pos ε).le b)
  intro σ τ D hD hsame E
  exact group_event_bound (RuleFamily.fixed (V := Fin n) G) (Real.one_le_exp hdp.1)
    hdp.2.1 hdp.2.2 σ τ D hD hsame E
