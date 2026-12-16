-- Prove2me | Theorems.hex_db.hex_8c.Thm_DenserPlanarSC_trigger_scan_two
-- name    : DenserPlanarSC.trigger_scan_two
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:46:18.470252+00:00
-- url     : https://prove2.me/theorems/db8cdcb7-6183-5ea1-8792-57e9fb66cfd2
-- title:
--   Data-triggered segmented increment at two selected positions
-- statement:
--   Fix zero-based positions $0\le i<j<n$. The data-triggered segmented increment has read-only enable $b$, trigger $t$, and little-endian data $x_0,\ldots,x_{n-1}$ in that wire order. Select just positions $i$ and $j$. Write
--   $$r=t\lor\bigvee_{k<i}x_k,\qquad g=\bigvee_{i<k<j}x_k,$$
--   where an empty disjunction is false. Prove that a reversible circuit with three clean ancillae, no dirty ancillae and at most $2j+3$ Toffolis implements
--   $$(x_i,x_j)\longmapsto (x_i\oplus(b\land r),\ x_j\oplus(b\land(g\lor(x_i\land r))))$$
--   while fixing all other inputs. Both expressions use the original data. No gate may target $b$, and the circuit must work on every input. The allowed gates are NOT, CNOT, Toffoli and AND uncomputation with its exact precondition. Clean wires must begin and end at zero.
--
--   This specializes the data-triggered scan to masks of Hamming weight two, with a budget determined by the last selected position.
-- source:
--   Derived two-position case of DenserPlanarSC.trigger_scan for Low et al., arXiv:2605.30455v1, Lemma 8. Related conditional workspace method in Khattar and Gidney, arXiv:2407.17966, Fig. 3.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_two (n : ℕ) (i j : Fin n) (hij : i < j) :
    ∃ C : List (RGate (n+2+3+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := 3) (e := 0) C (fun _ => True)
        (fun v =>
          let r := decide (∃ k : Fin (n+2), (1 ≤ k.val ∧ k.val ≤ i.val+1) ∧ v k = true)
          let g := decide (∃ k : Fin (n+2), (i.val+2 < k.val ∧ k.val < j.val+2) ∧ v k = true)
          xorWire (xorWire v j.succ.succ (v 0 && (g || (v i.succ.succ && r))))
            i.succ.succ (v 0 && r)) ∧
      toffoliCount C ≤ 2*j.val + 3 := by sorry
end DenserPlanarSC
