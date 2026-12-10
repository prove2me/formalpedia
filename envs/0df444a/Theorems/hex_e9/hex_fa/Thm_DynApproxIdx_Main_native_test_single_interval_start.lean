-- Prove2me | Theorems.hex_e9.hex_fa.Thm_DynApproxIdx_Main_native_test_single_interval_start
-- name    : DynApproxIdx.Main.native_test_single_interval_start
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T12:02:14.453226+00:00
-- url     : https://prove2.me/theorems/e9fa4fab-9aa8-57c8-adb3-cd7cf3966c62
-- title:
--   Test exactly one requested interval start on the physical candidate matcher
-- statement:
--   For a single candidate text start, the word RAM rejects an insufficient remaining text window immediately, or calls the physical approximate matcher once with the clipped endpoint. It returns exactly the Boolean membership test used in indexed interval reporting, for every common naming of the two fragment indexes and each query kind. Setup and return cost at most five bounded commands, independent of how many other starts lie in the same window.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, direct testing of the starts near split and clipping boundaries.

import Definitions.hex_02.hex_38.Def_DynApproxIdx_Main_NativeDirectCandidate

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeDirectCandidate

theorem native_test_single_interval_start : NativeDirectSpec ∧ IndexedDirectSpec ∧ NativeDirectCandidate.program.room := by sorry
end DynApproxIdx.Main
