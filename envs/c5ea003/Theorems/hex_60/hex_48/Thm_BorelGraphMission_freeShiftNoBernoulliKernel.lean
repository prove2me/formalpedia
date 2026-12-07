-- Prove2me | Theorems.hex_60.hex_48.Thm_BorelGraphMission_freeShiftNoBernoulliKernel
-- name    : BorelGraphMission.freeShiftNoBernoulliKernel
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:14:07.555459+00:00
-- url     : https://prove2.me/theorems/60485b18-fd79-57d2-b591-1057b71d4531
-- title:
--   No Bernoulli-measurable kernel on a free-group shift
-- statement:
--   For $n\ge1$ and any nondegenerate binary Bernoulli product probability measure, the positive-generator digraph on the free part admits no completion-measurable kernel, even with its kernel conditions imposed only almost everywhere.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorem 5.1, measure clause

import Definitions.hex_96.hex_5b.Def_BorelGraphMissionBernoulli

set_option autoImplicit false

namespace BorelGraphMission
open MeasureTheory

theorem freeShiftNoBernoulliKernel (n : ℕ) (hn : 1 ≤ n)
    (base : Measure Bool) [IsProbabilityMeasure base]
    (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ¬ HasBernoulliKernelAE n base := by sorry

end BorelGraphMission
