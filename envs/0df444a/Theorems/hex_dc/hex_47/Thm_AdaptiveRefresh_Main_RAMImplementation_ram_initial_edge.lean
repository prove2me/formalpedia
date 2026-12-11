-- Prove2me | Theorems.hex_dc.hex_47.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_initial_edge
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_initial_edge
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:51:30.030252+00:00
-- url     : https://prove2.me/theorems/dc470b21-013d-5b5a-a6f8-ad1a1aa25e36
-- title:
--   Writing one input edge to RAM
-- statement:
--   One loop iteration reads the next edge, records its ID, endpoints and half-edge indices, and advances the edge cursor in twenty-one instructions.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_initial_edge (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (idx : ℕ)
    (hidx : idx < G.length)
    (hpc : s.machine.pc = 22) (hh : s.machine.halted = false) (hd : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h11 : s.machine.nr 11 = 1)
    (h13 : s.machine.nr 13 = idx) (h14 : s.machine.nr 14 = 3 + 3 * idx)
    (h112 : s.machine.nr 112 = G.length)
    (hb : SampledBaseRegs (canonicalSampledBases n m) s.machine.nr) :
    let b := canonicalSampledBases n m
    let e := G[idx]
    ∃ s1, (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[21] s = s1 ∧
      s1.machine.pc = 22 ∧ s1.machine.halted = false ∧ s1.done = false ∧
      s1.work = s.work + 21 ∧ s1.history = s.history ∧ s1.G = s.G ∧
      s1.outputs = s.outputs ∧ s1.message = s.message ∧
      s1.machine.rm = s.machine.rm ∧ s1.machine.rr = s.machine.rr ∧
      s1.machine.nr 0 = 0 ∧ s1.machine.nr 11 = 1 ∧
      s1.machine.nr 13 = idx + 1 ∧ s1.machine.nr 14 = 3 + 3 * (idx + 1) ∧
      s1.machine.nr 112 = G.length ∧
      SampledBaseRegs b s1.machine.nr ∧
      s1.machine.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.machine.nm (b.edgeIdBase + idx) e.id)
        (b.edgeUBase + idx) e.u) (b.edgeVBase + idx) e.v)
        (b.halfEdgeIdxBase + (2 * idx + 1)) idx)
        (b.halfEdgeIdxBase + (2 * idx + 2)) idx := by sorry
