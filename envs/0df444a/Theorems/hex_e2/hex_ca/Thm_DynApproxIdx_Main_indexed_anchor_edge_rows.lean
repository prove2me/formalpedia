-- Prove2me | Theorems.hex_e2.hex_ca.Thm_DynApproxIdx_Main_indexed_anchor_edge_rows
-- name    : DynApproxIdx.Main.indexed_anchor_edge_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:24:34.751328+00:00
-- url     : https://prove2.me/theorems/e2ca84c3-64af-52fb-9fe8-deac6af5b98a
-- title:
--   Bounded reads of a substring’s edge anchors using a balanced run tree
-- statement:
--   The explicit raw anchor positions are identical to the true clipped-center list. Only edge row ordinals are examined, at one balanced path apiece.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows

namespace DynApproxIdx.Main

open DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.ClippedAnchor

theorem indexed_anchor_edge_rows (s : List ParseSymbol) (tree : RowSeq) (depth alpha reach : ℕ)
    (sound : Sound operations tree) (source : flatten tree=(parseRuns s).map packed) :
    let data:=select tree depth alpha reach
    data.1=centers s depth alpha reach ∧
      data.2=(offsets (parseRuns s).length (depth+reach)).length*(height tree+1) ∧
      data.2 ≤ (2*(depth+reach+1))*(height tree+1) ∧
      height tree ≤ Nat.clog 2 ((parseRuns s).length+1) := by sorry

end DynApproxIdx.Main
