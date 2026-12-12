-- Prove2me | Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T23:15:07.982719+00:00
-- url     : https://prove2.me/theorems/fecc9bc5-6ac8-5730-ae4d-10cce215703c
-- title:
--   Rank forest and heap initialization primitives
-- statement:
--   The RAM correctly initializes its endpoint trees and heap summaries, prepares a vertex refresh, and runs a framed geometric-gap collector.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_27.hex_9e.Thm_AdaptiveRefresh_Main_RAMImplementation_gapKernel_correct_of_depth
import Theorems.hex_72.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_heapUpdatePath_marks
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic
import Theorems.hex_d6.hex_a1.Thm_AdaptiveRefresh_Main_RAMImplementation_realToNat_outer_loop
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03 : (∀ (n arena d ut vt index links : ℕ) (G : AdaptiveRefresh.Main.Graph),
    AdaptiveRefresh.Main.ValidGraph n G →
      List.length G ≤ 2 ^ d →
        ut + List.length G ≤ arena →
          vt + List.length G ≤ arena →
            index + n ≤ arena →
              links + 2 ^ d * 2 ≤ arena →
                ∀ (s : VehicleRoutingSurvey.Routing.ArithmeticState),
                  s.pc = 0 →
                    s.halted = Bool.false →
                      s.nr 0 = 0 →
                        s.nr 133 = 1 →
                          s.nr 112 = List.length G →
                            s.nr 113 = 2 ^ d →
                              s.nr 120 = index →
                                s.nr 118 = links →
                                  s.nr 108 = ut →
                                    s.nr 109 = vt →
                                      (∀ (j : ℕ) (hj : j < List.length G),
                                          s.nm (ut + j) = G[j].u ∧ s.nm (vt + j) = G[j].v) →
                                        (∀ v < n,
                                            s.nm (index + v) =
                                              AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase arena d v) →
                                          (∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2) →
                                            (∀ (j : ℕ), arena ≤ j → s.rm j = 0) →
                                              ∃ k ≤ (24 * (d + 1) + 24) * List.length G + 3,
                                                have t :=
                                                  (VehicleRoutingSurvey.Routing.arithmeticStep
                                                        AdaptiveRefresh.Main.RAMImplementation.buildForestEntry)^[k]
                                                    s;
                                                t.pc = 48 ∧
                                                  t.halted = Bool.false ∧
                                                    AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv n arena d
                                                        (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d
                                                          fun j => Decidable.decide (j < List.length G))
                                                        t.nm t.rm ∧
                                                      (∀ (j : ℕ), j < 70 ∨ 76 < j → j ≠ 150 → t.nr j = s.nr j) ∧
                                                        (∀ (j : ℕ), j ≠ 70 → j ≠ 71 → t.rr j = s.rr j) ∧
                                                          ∀ (j : ℕ),
                                                            j < arena ∨ arena + n * (2 ^ d * 2) ≤ j →
                                                              t.nm j = s.nm j ∧ t.rm j = s.rm j) ∧
  (∀ (s : VehicleRoutingSurvey.Routing.ArithmeticState) (base width n : ℕ),
      0 < width →
        s.pc = 0 →
          s.halted = Bool.false →
            s.nr 0 = 0 →
              s.nr 133 = 1 →
                s.nr 100 = n →
                  s.nr 113 = width →
                    s.nr 135 = base →
                      ∃ k ≤ 9 * width + 14 * (width - 1) + 11,
                        have t :=
                          (VehicleRoutingSurvey.Routing.arithmeticStep
                                AdaptiveRefresh.Main.RAMImplementation.counterHeapInitCode)^[k]
                            s;
                        t.pc = 38 ∧
                          t.halted = Bool.false ∧
                            AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n width base (fun x => 0) t.nm t.rm ∧
                              (∀ (r : ℕ), r ≠ 21 → r ≠ 22 → r < 80 ∨ 89 < r → t.nr r = s.nr r) ∧
                                (∀ (r : ℕ), r ≠ 60 → r ≠ 61 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
                                  ∀ (addr : ℕ),
                                    addr < base ∨ base + 2 * width ≤ addr →
                                      t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) ∧
    (∀ (s : VehicleRoutingSurvey.Routing.ArithmeticState) (base width n d degHBase table start rem : ℕ)
        (invWeight thresh : ℝ) (degH degG : Fin n → ℝ),
        start + rem = width →
          n ≤ width →
            s.pc = 6 →
              s.halted = Bool.false →
                s.nr 0 = 0 →
                  s.nr 13 = d →
                    s.nr 100 = n →
                      s.nr 103 = degHBase →
                        s.nr 113 = width →
                          s.nr 120 = table →
                            s.nr 133 = 1 →
                              s.nr 136 = base →
                                s.nr 21 = start →
                                  s.rr 20 = invWeight →
                                    s.rr 65 = -1 →
                                      s.rr 141 = thresh →
                                        (∀ (v : Fin n), degHBase + ↑v < base) →
                                          (∀ (v : Fin n), table + ↑v < base ∧ s.nm (table + ↑v) + 1 < base) →
                                            (∀ (v : Fin n),
                                                s.nm (degHBase + ↑v) < 2 ^ (d + 1) ∧
                                                  ↑(s.nm (degHBase + ↑v)) * invWeight = degH v) →
                                              (∀ (v : Fin n), s.rm (s.nm (table + ↑v) + 1) = degG v) →
                                                ∃ k ≤ (25 + (d + 1) * (5 * d + 10)) * rem + 1,
                                                  have t :=
                                                    (VehicleRoutingSurvey.Routing.arithmeticStep
                                                          AdaptiveRefresh.Main.RAMImplementation.degreeLeavesCode)^[k]
                                                      s;
                                                  t.pc = 51 ∧
                                                    t.halted = Bool.false ∧
                                                      (∀ (r : ℕ), r < 15 ∨ 23 ≤ r → t.nr r = s.nr r) ∧
                                                        (∀ (r : ℕ),
                                                            r ≠ 60 →
                                                              r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → t.rr r = s.rr r) ∧
                                                          (∀ (v : ℕ),
                                                              start ≤ v →
                                                                v < width →
                                                                  (t.rm (base + (width + v)) =
                                                                      if hv : v < n then
                                                                        if thresh < |degH ⟨v, hv⟩ - degG ⟨v, hv⟩| then 1
                                                                        else 0
                                                                      else -1) ∧
                                                                    t.nm (base + (width + v)) =
                                                                      if v < n then v else 0) ∧
                                                            ∀ (addr : ℕ),
                                                              addr < base + (width + start) ∨
                                                                  base + (width + width) ≤ addr →
                                                                t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) ∧
      (∀ (tail : AdaptiveRefresh.Main.OnlineProgram) (n m b T cap base : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph)
          (dec : Bool) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ) (q : ℝ)
          (s : AdaptiveRefresh.Main.InteractionState) (position offset length : ℕ),
          AdaptiveRefresh.Main.RAMImplementation.GapCollectorInput s q base position offset length →
            s.machine.nr 43 = 0 →
              length ≤ cap →
                position + length ≤ base →
                  q ∈ Set.Icc 0 1 →
                    (∀ (i : ℕ), ω i ∈ Set.Ico 0 1) →
                      have selected :=
                        AdaptiveRefresh.Main.RAMImplementation.gapSelect q ω s.history.2.2.length offset length;
                      ∃ steps ≤ (19 + 18 * (cap.log2 + 1)) * (selected.length + 1),
                        AdaptiveRefresh.Main.RAMImplementation.GapDrawTrace
                            (AdaptiveRefresh.Main.onlineStep
                              (AdaptiveRefresh.Main.RAMImplementation.GuardedGapCollector.gapCollectorProgram tail) n m
                              b T η G dec S ω)
                            s steps q ω s.history.2.2.length length ∧
                          have a :=
                            (AdaptiveRefresh.Main.onlineStep
                                  (AdaptiveRefresh.Main.RAMImplementation.GuardedGapCollector.gapCollectorProgram tail)
                                  n m b T η G dec S ω)^[steps]
                              s;
                          a.machine.pc = 35 ∧
                            a.machine.nr 51 = position + selected.length ∧
                              (∀ j < base,
                                  a.machine.nm j =
                                    AdaptiveRefresh.Main.RAMImplementation.writeSelectedPositions s.machine.nm position
                                      selected j) ∧
                                (∀ addr < base, a.machine.rm addr = s.machine.rm addr) ∧
                                  (∀ (r : ℕ), r < 40 ∨ 53 ≤ r → a.machine.nr r = s.machine.nr r) ∧
                                    (∀ (r : ℕ), r < 40 ∨ 45 ≤ r → a.machine.rr r = s.machine.rr r) ∧
                                      a.work = s.work + steps ∧
                                        a.history.2.2.length =
                                            s.history.2.2.length +
                                              AdaptiveRefresh.Main.RAMImplementation.GuardedGapCollector.draws q ω
                                                s.history.2.2.length length ∧
                                          a.history.1 = s.history.1 ∧
                                            a.history.2.1 = s.history.2.1 ∧
                                              a.G = s.G ∧
                                                a.outputs = s.outputs ∧
                                                  a.message = s.message ∧
                                                    a.done = Bool.false ∧ a.machine.halted = Bool.false) ∧
        (∀ {n : ℕ} (s : VehicleRoutingSurvey.Routing.ArithmeticState) (base width : ℕ) (score : Fin n → ℝ),
            0 < width →
              s.pc = 0 →
                s.halted = Bool.false →
                  s.nr 86 = base →
                    s.nr 85 = width - 1 →
                      (∀ v < width,
                          (s.rm (base + (width + v)) = if h : v < n then score ⟨v, h⟩ else -1) ∧
                            s.nm (base + (width + v)) = if v < n then v else 0) →
                        s.rm (base + 0) = 0 ∧ s.nm (base + 0) = 0 →
                          have t :=
                            (VehicleRoutingSurvey.Routing.arithmeticStep
                                  AdaptiveRefresh.Main.RAMImplementation.heapBottomUpCode)^[14 * (width - 1) + 3]
                              s;
                          t.pc = 20 ∧
                            t.halted = Bool.false ∧
                              AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n width base score t.nm t.rm ∧
                                (∀ (r : ℕ), r < 80 ∨ 89 < r → t.nr r = s.nr r) ∧
                                  (∀ (r : ℕ), r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
                                    ∀ (addr : ℕ),
                                      addr < base + 1 ∨ base + width ≤ addr →
                                        t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) ∧
          ∀ {n : ℕ} (s : VehicleRoutingSurvey.Routing.ArithmeticState)
            (d headHBase nextHBase table leaf posStart gapScratchBase worklistBase treeBase len : ℕ) (u : Fin n)
            (xs : List ℕ) (p : ℝ),
            s.pc = 0 →
              s.halted = Bool.false →
                s.nr 0 = 0 →
                  s.nr 10 = ↑u →
                    s.nr 104 = headHBase →
                      s.nr 105 = nextHBase →
                        s.nr 114 = d →
                          s.nr 117 = leaf →
                            s.nr 120 = table →
                              s.nr 133 = 1 →
                                s.nr 137 = worklistBase →
                                  s.nr 138 = posStart →
                                    s.nr 139 = gapScratchBase →
                                      s.rr 131 = p →
                                        s.nm (headHBase + ↑u) = xs.headD 0 →
                                          xs.Nodup →
                                            (∀ x ∈ xs, 0 < x) →
                                              (∀ x ∈ xs,
                                                  s.nm (nextHBase + x) =
                                                    AdaptiveRefresh.Main.RAMImplementation.listNext xs x) →
                                                (∀ x ∈ xs, nextHBase + x < worklistBase) →
                                                  s.nm (table + ↑u) = treeBase →
                                                    table + ↑u < worklistBase →
                                                      s.rm (treeBase + 1) = ↑len →
                                                        len < 2 ^ (d + 1) →
                                                          ∃ k ≤ 6 * xs.length + (d + 1) * (5 * d + 10) + 25,
                                                            have t :=
                                                              (VehicleRoutingSurvey.Routing.arithmeticStep
                                                                    AdaptiveRefresh.Main.RAMImplementation.refreshPrepCode)^[k]
                                                                s;
                                                            t.pc = 38 ∧
                                                              t.halted = Bool.false ∧
                                                                t.nr 40 = len ∧
                                                                  t.nr 41 = gapScratchBase ∧
                                                                    t.nr 55 = treeBase ∧
                                                                      t.nr 56 = d ∧
                                                                        t.nr 57 = leaf ∧
                                                                          t.nr 58 = posStart ∧
                                                                            t.nr 147 = worklistBase + xs.length ∧
                                                                              t.rr 40 = p ∧
                                                                                (∀ (i : ℕ) (hi : i < xs.length),
                                                                                    t.nm (worklistBase + i) = xs[i]) ∧
                                                                                  (∀ (addr : ℕ),
                                                                                      addr < worklistBase ∨
                                                                                          worklistBase + xs.length ≤
                                                                                            addr →
                                                                                        t.nm addr = s.nm addr) ∧
                                                                                    t.rm = s.rm ∧
                                                                                      (∀ (r : ℕ),
                                                                                          r < 13 ∨
                                                                                              23 ≤ r ∧
                                                                                                r ≠ 40 ∧
                                                                                                  r ≠ 41 ∧
                                                                                                    (r < 55 ∨ 58 < r) ∧
                                                                                                      r ≠ 144 ∧
                                                                                                        r ≠ 145 ∧
                                                                                                          r ≠ 146 ∧
                                                                                                            r ≠ 147 →
                                                                                            t.nr r = s.nr r) ∧
                                                                                        ∀ (r : ℕ),
                                                                                          r ≠ 40 →
                                                                                            r ≠ 60 →
                                                                                              r ≠ 64 → t.rr r = s.rr r := by sorry
