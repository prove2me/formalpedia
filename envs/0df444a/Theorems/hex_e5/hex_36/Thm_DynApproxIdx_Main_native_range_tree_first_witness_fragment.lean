-- Prove2me | Theorems.hex_e5.hex_36.Thm_DynApproxIdx_Main_native_range_tree_first_witness_fragment
-- name    : DynApproxIdx.Main.native_range_tree_first_witness_fragment
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:56:26.318969+00:00
-- url     : https://prove2.me/theorems/e536d54d-153e-5b4b-9285-07b15387d6b3
-- title:
--   Find one live point in a rectangle on the native word RAM
-- statement:
--   With the same live range-tree representation and word-size bound as range reporting, the fixed witness fragment consumes a rectangle and returns no output when it is empty or a single live point ordinal in the rectangle when it is nonempty. It returns in O(log²(n + 2)) native instructions independently of the number of points in the rectangle. It preserves the range-tree heap throughout, uses only the 128 register and scratch words beyond its initial storage, and leaves the unread stream tail and prior output intact.
-- source:
--   Auxiliary early-exit specialization of the same range tree. Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, §8.1, Fact 8.3, p. 44 (PDF p. 46). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls

theorem DynApproxIdx.Main.native_range_tree_first_witness_fragment :
    DynApproxIdx.Main.RangeTree.LiveCalls.FirstSpec := by
  sorry
