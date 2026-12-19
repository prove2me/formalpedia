-- Prove2me | Theorems.hex_e0.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_height_initialization
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_height_initialization
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:28:51.635806+00:00
-- url     : https://prove2.me/theorems/e04116bd-c882-5bd0-92a6-eca456c804c5
-- title:
--   Sampler initialization reaches the loop with its height invariant
-- statement:
--   Sampler initialization reaches the loop with its height invariant.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_height_initialization :
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S S' : Strategy)
    (ω : ℕ → ℝ) (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1),
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let H := (List.range G.length).filter (fun i => decide (ω i < budgetSamplingRate K m η (initialMaxDegree n G)))
    ∃ k ≤ (61 + 106 * G.length + (12 * n + 15 * G.length + 8 +
        (6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) * (5 * (max 2 m).log2 + 10) + 32))) +
        4 + ((6 * d + 22) + (6 * n + 10) + (7 * width + 5) + (8 * G.length + 2) +
          ((24 * (d + 1) + 24) * G.length + 3)) +
        (12 + (9 * width + 14 * (width - 1) + 11) +
          ((25 + (d + 1) * (5 * d + 10)) * width + 14 * (width - 1) + 12)),
      ∃ halves w,
        let s := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
        let ref := budgetRefreshRun K m n G η T false S' ω G.length
        s.work = k ∧ s.history = ([], [], (List.range G.length).map ω) ∧
        s.outputs = [] ∧ s.message = ([], []) ∧
        ref.live = G ∧ ref.pending = [] ∧ ref.stopped = false ∧
        ref.refreshes = 0 ∧ ref.deletions = 0 ∧ ref.history = ([], [], (List.range G.length).map ω) ∧
        SampledLoopInv K n m T η G s H halves w (fun j => decide (j < G.length)) ref) := by sorry

end AdaptiveRefresh.Main.Reduction
