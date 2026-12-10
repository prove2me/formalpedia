-- Prove2me | Theorems.hex_e4.hex_f9.Thm_DynApproxIdx_Main_native_clipped_interval_candidate_lookup
-- name    : DynApproxIdx.Main.native_clipped_interval_candidate_lookup
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T12:00:59.723739+00:00
-- url     : https://prove2.me/theorems/e4f9df9c-6f1d-5a4b-9574-751de74d0fcd
-- title:
--   Test one interval using stored pattern cuts, clipped edges, and global seeds
-- statement:
--   Given a sorted array of seed positions, the pattern cuts, the local edge coordinates, and the named parse directory, the word RAM computes the indexed interval test. It uses one binary search on the seed array. A negative probe tests at most the product of the cut count, the edge count and four times the error budget plus one, followed by at most twice the budget plus one terminal starts. Both distance functions are supported. The input, output and stored directory are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, approximate occurrence reporting using clipped fragments and global anchors.

import Definitions.hex_48.hex_71.Def_DynApproxIdx_Main_NativeIntervalLookup

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeIntervalLookup

theorem native_clipped_interval_candidate_lookup : LookupSpec ∧ IndexedLookupSpec ∧ NativeIntervalLookup.program.room := by sorry
end DynApproxIdx.Main
