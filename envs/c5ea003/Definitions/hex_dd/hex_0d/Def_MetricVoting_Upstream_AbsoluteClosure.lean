-- Prove2me | Definitions.hex_dd.hex_0d.Def_MetricVoting_Upstream_AbsoluteClosure
-- name    : MetricVoting_Upstream_AbsoluteClosure
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:08:46.15849+00:00
-- url     : https://prove2.me/theorems/dd0de1b6-66b8-5add-ae7c-155e94d6f772
-- title:
--   Unconditional absolute upstream closure
-- statement:
--   The fixed-length Maximal component and the already closed pruned Stable
--   component supply one bounded-randomness witness that is uniform over finite
--   voter and candidate types.  Applying the biased-metric characterization then
--   gives the absolute good-list data consumed by the Gibbs results.

import Definitions.hex_8d.hex_b9.Def_MetricVoting_Upstream_AbsoluteBoundedRandomness
import Definitions.hex_65.hex_83.Def_MetricVoting_Upstream_MaximalMetric

/-!
# Unconditional absolute upstream closure

The fixed-length Maximal component and the already closed pruned Stable
component supply one bounded-randomness witness that is uniform over finite
voter and candidate types.  Applying the biased-metric characterization then
gives the absolute good-list data consumed by the Gibbs results.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

noncomputable section

universe u v

/-- Absolute bounded-randomness data with no remaining upstream hypothesis. -/
def absoluteBoundedRandomnessData :
    Gibbs.AbsoluteBoundedRandomnessData.{u, v} :=
  absoluteBoundedRandomnessData_of_maximalComponents
    boundedMaximalListLength boundedMaximalListLength_pos
    (fun _C ↦ by
      intro V _ _ _ _ sigma
      exact exists_boundedMaximalList sigma)

/-- Absolute good-list data obtained from the unconditional bounded-randomness
witness by the biased-metric characterization. -/
def absoluteGoodListData : Gibbs.AbsoluteGoodListData.{u, v} :=
  absoluteBoundedRandomnessData.toGoodListData

end

end MetricVoting.Upstream


