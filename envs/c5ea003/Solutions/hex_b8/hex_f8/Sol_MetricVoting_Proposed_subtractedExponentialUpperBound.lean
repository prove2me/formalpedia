-- Prove2me | solution 1 for MetricVoting.Proposed.subtractedExponentialUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @ssakaue
-- created : 2026-12-04T07:35:23.072568+00:00
-- url     : https://prove2.me/submissions/aac529f0-586a-4097-9dd9-bdb8268fac9c

import Definitions.hex_42.hex_22.Def_MetricVoting_CameraReady_Upper_Distortion
import Definitions.hex_54.hex_c8.Def_MetricVoting_CameraReady_Upper_Sensitivity

set_option autoImplicit false

namespace MetricVoting.Proposed

noncomputable section

universe v

theorem subtractedRule_guarantees : SimultaneousGuarantees subtractedRule.{v} := by
  have hB : 0 < 2 * a * temperatureCoefficient :=
    mul_pos (mul_pos (by norm_num) (by linarith [four_le_a])) temperatureCoefficient_pos
  refine ⟨sensitivityCoefficient, 2 * a * temperatureCoefficient, sizeThreshold,
    sensitivityCoefficient_pos, hB, sizeThreshold_two, ?_⟩
  intro C _ _
  refine ⟨subtractedRule_distortion C, ?_⟩
  intro V _ _
  exact ⟨subtractedRule_sensitivity, subtractedRule_privacy⟩



end
end MetricVoting.Proposed

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v


theorem solution : SubtractedExponentialUpperBound.{v} :=
  ⟨subtractedRule, usesSubtractedRule, subtractedRule_guarantees⟩
