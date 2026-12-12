-- Prove2me | Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T23:11:44.294147+00:00
-- url     : https://prove2.me/theorems/fbbb7bdb-2d95-54cc-892a-e1dee02ee3e2
-- title:
--   Counter and degree heap maintenance
-- statement:
--   Counter contraction and the degree-heap updates preserve the sampled repair invariants.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_6a.hex_32.Thm_AdaptiveRefresh_Main_RAMImplementation_counterPathKernel_restores_heap
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic
import Theorems.hex_a6.hex_c9.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_correct
import Theorems.hex_e3.hex_f7.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_nr_rr_frame
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02 : (∀ {n : ℕ} (s : AdaptiveRefresh.Main.InteractionState)
    (m bk T d edgeUBase edgeVBase table leaf links counterHeapBase treeBase : ℕ) (η : ℝ)
    (G : AdaptiveRefresh.Main.Graph) (dec : Bool) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ) (alive : ℕ → Bool)
    (u : Fin n) (est : Fin n → ℝ),
    s.machine.pc = 0 →
      s.machine.halted = Bool.false →
        s.done = Bool.false →
          n ≤ 2 ^ d →
            s.machine.nr 0 = 0 →
              s.machine.nr 10 = ↑u →
                s.machine.nr 108 = edgeUBase →
                  s.machine.nr 109 = edgeVBase →
                    s.machine.nr 113 = 2 ^ d →
                      s.machine.nr 114 = d →
                        s.machine.nr 117 = leaf →
                          s.machine.nr 118 = links →
                            s.machine.nr 120 = table →
                              s.machine.nr 133 = 1 →
                                s.machine.nr 135 = counterHeapBase →
                                  AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree s.machine.rm treeBase alive d
                                      1 →
                                    s.machine.nm (table + ↑u) = treeBase →
                                      table + ↑u < counterHeapBase →
                                        treeBase + 2 ^ (d + 1) ≤ counterHeapBase →
                                          (∀ x < 2 ^ d * 2, s.machine.nm (links + x) = x / 2) →
                                            links + 2 ^ d * 2 ≤ counterHeapBase →
                                              AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n (2 ^ d)
                                                  counterHeapBase est s.machine.nm s.machine.rm →
                                                ω s.history.2.2.length ∈ Set.Ico 0 1 →
                                                  (∀
                                                      l ∈
                                                        AdaptiveRefresh.Main.RAMImplementation.activeTreeLeaves alive d
                                                          1,
                                                      have idx := s.machine.nm (leaf + l);
                                                      ∃ (x : idx < List.length G),
                                                        s.machine.nm (edgeUBase + idx) = G[idx].u ∧
                                                          s.machine.nm (edgeVBase + idx) = G[idx].v ∧
                                                            G[idx].u < n ∧
                                                              G[idx].v < n ∧
                                                                (G[idx].u = ↑u ∨ G[idx].v = ↑u) ∧
                                                                  leaf + l < counterHeapBase ∧
                                                                    edgeUBase + idx < counterHeapBase ∧
                                                                      edgeVBase + idx < counterHeapBase) →
                                                    have leaves :=
                                                      AdaptiveRefresh.Main.RAMImplementation.activeTreeLeaves alive d 1;
                                                    have est1 := Function.update est u 0;
                                                    have est' :=
                                                      match (motive := Option ℕ → Fin n → ℝ)
                                                        leaves[⌊ω s.history.2.2.length * ↑leaves.length⌋₊]? with
                                                      | Option.none => est1
                                                      | Option.some l =>
                                                        have e :=
                                                          List.getD G (s.machine.nm (leaf + l))
                                                            { id := 0, u := 0, v := 0, weight := 0 };
                                                        have other := if e.u = ↑u then e.v else e.u;
                                                        fun w => est1 w + if ↑w = other then ↑leaves.length else 0;
                                                    ∃ k ≤ 30 * (d + 1) + 9 * d + 52,
                                                      have t :=
                                                        (AdaptiveRefresh.Main.onlineStep
                                                              AdaptiveRefresh.Main.RAMImplementation.counterContractCode
                                                              n m bk T η G dec S ω)^[k]
                                                          s;
                                                      t.machine.pc = 98 ∧
                                                        t.machine.halted = Bool.false ∧
                                                          t.done = Bool.false ∧
                                                            t.work = s.work + k ∧
                                                              t.history =
                                                                  (s.history.1, s.history.2.1,
                                                                    s.history.2.2 ++ [ω s.history.2.2.length]) ∧
                                                                t.G = s.G ∧
                                                                  t.outputs = s.outputs ∧
                                                                    t.message = s.message ∧
                                                                      AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                          n (2 ^ d) counterHeapBase est' t.machine.nm
                                                                          t.machine.rm ∧
                                                                        (∀ (r : ℕ),
                                                                            r ≠ 21 →
                                                                              r ≠ 22 →
                                                                                r < 60 ∨ 67 ≤ r ∧ (r < 80 ∨ 89 < r) →
                                                                                  t.machine.nr r = s.machine.nr r) ∧
                                                                          (∀ (r : ℕ),
                                                                              r < 60 ∨ 66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81 →
                                                                                t.machine.rr r = s.machine.rr r) ∧
                                                                            ∀ (addr : ℕ),
                                                                              addr < counterHeapBase ∨
                                                                                  counterHeapBase + 2 * 2 ^ d ≤ addr →
                                                                                t.machine.nm addr = s.machine.nm addr ∧
                                                                                  t.machine.rm addr =
                                                                                    s.machine.rm addr) ∧
  (∀ {n : ℕ} (s : VehicleRoutingSurvey.Routing.ArithmeticState) (d degHBase links table base : ℕ)
      (invWeight thresh degH_u degG_u : ℝ) (u : Fin n) (score : Fin n → ℝ),
      s.pc = 0 →
        s.halted = Bool.false →
          n ≤ 2 ^ d →
            s.nr 0 = 0 →
              s.nr 21 = ↑u →
                s.nr 103 = degHBase →
                  s.nr 113 = 2 ^ d →
                    s.nr 114 = d →
                      s.nr 118 = links →
                        s.nr 120 = table →
                          s.nr 133 = 1 →
                            s.nr 136 = base →
                              s.rr 20 = invWeight →
                                s.rr 141 = thresh →
                                  s.nm (degHBase + ↑u) < 2 ^ (d + 1) ∧ ↑(s.nm (degHBase + ↑u)) * invWeight = degH_u →
                                    s.rm (s.nm (table + ↑u) + 1) = degG_u →
                                      (∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2) →
                                        links + 2 ^ d * 2 ≤ base →
                                          AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n (2 ^ d) base score s.nm
                                              s.rm →
                                            have newScore := if thresh < |degH_u - degG_u| then 1 else 0;
                                            ∃ k ≤ (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32,
                                              have t :=
                                                (VehicleRoutingSurvey.Routing.arithmeticStep
                                                      AdaptiveRefresh.Main.RAMImplementation.degreeVertexUpdateCode)^[k]
                                                  s;
                                              t.pc = 62 ∧
                                                t.halted = Bool.false ∧
                                                  AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n (2 ^ d) base
                                                      (Function.update score u newScore) t.nm t.rm ∧
                                                    (∀ (r : ℕ),
                                                        r < 13 ∨ 23 ≤ r ∧ (r < 80 ∨ 89 < r) →
                                                          r ≠ 14 → t.nr r = s.nr r) ∧
                                                      (∀ (r : ℕ),
                                                          r ≠ 60 →
                                                            r ≠ 61 →
                                                              r ≠ 62 →
                                                                r ≠ 63 → r ≠ 64 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
                                                        ∀ (addr : ℕ),
                                                          addr < base ∨ base + 2 * 2 ^ d ≤ addr →
                                                            t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) ∧
    ∀ {n : ℕ} (s : VehicleRoutingSurvey.Routing.ArithmeticState) (G : AdaptiveRefresh.Main.Graph)
      (d degHBase headHBase nextHBase edgeUBase edgeVBase halfEdgeIdxBase links table base worklistBase rem : ℕ)
      (u : Fin n) (xs_new : List ℕ) (invWeight thresh : ℝ) (degH degG score : Fin n → ℝ),
      s.pc = 0 →
        s.halted = Bool.false →
          n ≤ 2 ^ d →
            s.nr 0 = 0 →
              s.nr 10 = ↑u →
                s.nr 103 = degHBase →
                  s.nr 104 = headHBase →
                    s.nr 105 = nextHBase →
                      s.nr 108 = edgeUBase →
                        s.nr 109 = edgeVBase →
                          s.nr 110 = halfEdgeIdxBase →
                            s.nr 113 = 2 ^ d →
                              s.nr 114 = d →
                                s.nr 118 = links →
                                  s.nr 120 = table →
                                    s.nr 133 = 1 →
                                      s.nr 136 = base →
                                        s.nr 137 = worklistBase →
                                          s.nr 147 = worklistBase + rem →
                                            s.rr 20 = invWeight →
                                              s.rr 141 = thresh →
                                                (∀ (v : Fin n), degHBase + ↑v < base) →
                                                  (∀ (v : Fin n), table + ↑v < base ∧ s.nm (table + ↑v) + 1 < base) →
                                                    (∀ (v : Fin n),
                                                        s.nm (degHBase + ↑v) < 2 ^ (d + 1) ∧
                                                          ↑(s.nm (degHBase + ↑v)) * invWeight = degH v) →
                                                      (∀ (v : Fin n), s.rm (s.nm (table + ↑v) + 1) = degG v) →
                                                        (∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2) →
                                                          links + 2 ^ d * 2 ≤ base →
                                                            base + 2 * 2 ^ d ≤ worklistBase →
                                                              (∀ (i : ℕ),
                                                                  worklistBase ≤ i →
                                                                    i < worklistBase + rem →
                                                                      have h := s.nm i;
                                                                      have idx := s.nm (halfEdgeIdxBase + h);
                                                                      ∃ (x : idx < List.length G),
                                                                        s.nm (edgeUBase + idx) = G[idx].u ∧
                                                                          s.nm (edgeVBase + idx) = G[idx].v ∧
                                                                            G[idx].u < n ∧
                                                                              G[idx].v < n ∧
                                                                                halfEdgeIdxBase + h < base ∧
                                                                                  edgeUBase + idx < base ∧
                                                                                    edgeVBase + idx < base) →
                                                                s.nm (headHBase + ↑u) = xs_new.headD 0 →
                                                                  headHBase + ↑u < base →
                                                                    xs_new.Nodup →
                                                                      (∀ x ∈ xs_new,
                                                                          have idx := s.nm (halfEdgeIdxBase + x);
                                                                          0 < x ∧
                                                                            nextHBase + x < base ∧
                                                                              s.nm (nextHBase + x) =
                                                                                  AdaptiveRefresh.Main.RAMImplementation.listNext
                                                                                    xs_new x ∧
                                                                                ∃ (x_1 : idx < List.length G),
                                                                                  s.nm (edgeUBase + idx) = G[idx].u ∧
                                                                                    s.nm (edgeVBase + idx) = G[idx].v ∧
                                                                                      G[idx].u < n ∧
                                                                                        G[idx].v < n ∧
                                                                                          halfEdgeIdxBase + x < base ∧
                                                                                            edgeUBase + idx < base ∧
                                                                                              edgeVBase + idx < base) →
                                                                        AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                            n (2 ^ d) base score s.nm s.rm →
                                                                          (∀ (w : Fin n),
                                                                              (score w =
                                                                                  if thresh < |degH w - degG w| then 1
                                                                                  else 0) ∨
                                                                                w = u ∨
                                                                                  (∃ i,
                                                                                      worklistBase ≤ i ∧
                                                                                        i < worklistBase + rem ∧
                                                                                          have idx :=
                                                                                            s.nm
                                                                                              (halfEdgeIdxBase +
                                                                                                s.nm i);
                                                                                          (List.getD G idx
                                                                                                  { id := 0, u := 0,
                                                                                                    v := 0,
                                                                                                    weight := 0 }).u =
                                                                                              ↑w ∨
                                                                                            (List.getD G idx
                                                                                                  { id := 0, u := 0,
                                                                                                    v := 0,
                                                                                                    weight := 0 }).v =
                                                                                              ↑w) ∨
                                                                                    ∃ x ∈ xs_new,
                                                                                      have idx :=
                                                                                        s.nm (halfEdgeIdxBase + x);
                                                                                      (List.getD G idx
                                                                                              { id := 0, u := 0, v := 0,
                                                                                                weight := 0 }).u =
                                                                                          ↑w ∨
                                                                                        (List.getD G idx
                                                                                              { id := 0, u := 0, v := 0,
                                                                                                weight := 0 }).v =
                                                                                          ↑w) →
                                                                            have target := fun v =>
                                                                              if thresh < |degH v - degG v| then 1
                                                                              else 0;
                                                                            have stepDeg :=
                                                                              (d + 1) * (5 * d + 10) + 15 * (d + 1) +
                                                                                32;
                                                                            ∃
                                                                              k ≤
                                                                                stepDeg +
                                                                                    (2 * stepDeg + 10) *
                                                                                      (rem + xs_new.length) +
                                                                                  6,
                                                                              have t :=
                                                                                (VehicleRoutingSurvey.Routing.arithmeticStep
                                                                                      AdaptiveRefresh.Main.RAMImplementation.refreshPostCode)^[k]
                                                                                  s;
                                                                              t.pc = 334 ∧
                                                                                t.halted = Bool.false ∧
                                                                                  AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                                      n (2 ^ d) base target t.nm t.rm ∧
                                                                                    (∀ (r : ℕ),
                                                                                        r < 13 ∨
                                                                                            23 ≤ r ∧ (r < 80 ∨ 89 < r) →
                                                                                          r ≠ 14 →
                                                                                            r ≠ 144 →
                                                                                              r ≠ 148 →
                                                                                                r ≠ 149 →
                                                                                                  t.nr r = s.nr r) ∧
                                                                                      (∀ (r : ℕ),
                                                                                          r ≠ 60 →
                                                                                            r ≠ 61 →
                                                                                              r ≠ 62 →
                                                                                                r ≠ 63 →
                                                                                                  r ≠ 64 →
                                                                                                    r ≠ 80 →
                                                                                                      r ≠ 81 →
                                                                                                        t.rr r =
                                                                                                          s.rr r) ∧
                                                                                        ∀ (addr : ℕ),
                                                                                          addr < base ∨
                                                                                              base + 2 * 2 ^ d ≤ addr →
                                                                                            t.nm addr = s.nm addr ∧
                                                                                              t.rm addr = s.rm addr := by sorry
