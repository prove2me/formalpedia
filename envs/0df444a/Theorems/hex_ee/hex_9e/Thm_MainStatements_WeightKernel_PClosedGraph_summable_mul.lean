-- Prove2me | Theorems.hex_ee.hex_9e.Thm_MainStatements_WeightKernel_PClosedGraph_summable_mul
-- name    : MainStatements.WeightKernel.PClosedGraph.summable_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:18:32.478425+00:00
-- url     : https://prove2.me/theorems/ee9e6788-ee05-5fa0-9efe-c192f407cb5d
-- title:
--   PClosed Graph: summable mul
-- statement:
--   The PClosed Graph construction uses the summable mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PClosedGraph.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PClosedGraph.lean#L20-L24

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib
import Definitions.hex_56.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PClosedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PClosedGraph
variable {Ω I : Type} [MeasurableSpace Ω] {m : Measure Ω} {u : I → Ω → ℂ}

theorem MainStatements.WeightKernel.PClosedGraph.summable_mul {x : Ω} {M : ℝ} (hM : ∀ i, ‖u i x‖ ≤ M) (a : I → ℂ) (ha : Summable fun i => ‖a i‖) :
    Summable (fun i => a i * u i x) := by sorry
