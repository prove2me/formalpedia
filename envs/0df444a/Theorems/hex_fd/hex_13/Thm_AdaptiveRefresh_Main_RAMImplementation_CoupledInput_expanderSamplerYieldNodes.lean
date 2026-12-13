-- Prove2me | Theorems.hex_fd.hex_13.Thm_AdaptiveRefresh_Main_RAMImplementation_CoupledInput_expanderSamplerYieldNodes
-- name    : AdaptiveRefresh.Main.RAMImplementation.CoupledInput.expanderSamplerYieldNodes
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-13T00:01:58.040394+00:00
-- url     : https://prove2.me/theorems/fd1386ac-dfc4-5d91-bd01-4aa0bc660e80
-- title:
--   Aligned sampler checkpoint for each output of a terminating run
-- statement:
--   For a valid sampled RAM execution whose coupled reference run stops by its horizon, the RAM terminates. For each output at index j, an aligned private checkpoint reaches the corresponding yield with exactly j earlier outputs.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.expanderSamplerYieldNodes (e : CoupledInput) (valid : e.Valid)
    (horizon : (e.actual e.horizon).stopped = true) :
    ∃ stop, (e.run stop).done = true ∧
      ∀ j o, (e.run stop).outputs[j]? = some o →
        ∃ a : e.Node, e.Aligned a ∧ YieldInfo a o ∧ a.s.outputs.length = j := by sorry
