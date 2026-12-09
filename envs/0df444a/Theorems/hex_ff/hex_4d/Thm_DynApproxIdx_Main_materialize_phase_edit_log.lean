-- Prove2me | Theorems.hex_ff.hex_4d.Thm_DynApproxIdx_Main_materialize_phase_edit_log
-- name    : DynApproxIdx.Main.materialize_phase_edit_log
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:27:03.729775+00:00
-- url     : https://prove2.me/theorems/ff4db539-09d1-5fdc-9d73-a346ebea671f
-- title:
--   Materialize a phase snapshot by merging forward edit scans
-- statement:
--   Given a frozen text and a chronological log of q operations, reconstruct exactly the updated text without building intermediate texts. Encode each operation by at most three forward-scan records and merge adjacent groups through ceil(log₂ q) balanced levels. Each merge decision consumes a record from at least one group. Every level contains at most 3q records, the total number of merge decisions is at most 3q ceil(log₂ q), and the final scan consumes at most the length of the input snapshot. The empty log returns the original text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Constructive alternative to keeping an online persistent text tree for the snapshot used by each phase of Appendix A. The paper does not state this merge algorithm.

import Definitions.hex_6e.hex_55.Def_DynApproxIdx_Main_SnapshotMerge

namespace DynApproxIdx.Main

theorem materialize_phase_edit_log (T : List ℕ) (ops : List Op) :
    let fs := TextScan.editPlans T.length ops
    let d := Nat.clog 2 ops.length
    TextScan.materialize T ops = ops.foldl (fun t o => o.apply t) T ∧
    (TextScan.levels d fs).length ≤ 1 ∧
    (∀ i, TextScan.volume (TextScan.levels i fs) ≤ 3*ops.length) ∧
    TextScan.totalCost d fs ≤ 3*ops.length*d ∧
    ∀ f ∈ TextScan.levels d fs, TextScan.consumed f ≤ T.length := by sorry

end DynApproxIdx.Main
