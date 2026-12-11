-- Prove2me | Theorems.hex_fc.hex_52.Thm_DynApproxIdx_Main_native_frozen_scan_matches_compaction
-- name    : DynApproxIdx.Main.native_frozen_scan_matches_compaction
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:42:07.965269+00:00
-- url     : https://prove2.me/theorems/fc525dee-3ec4-548d-893b-71b1217b6461
-- title:
--   Identify the native frozen scan with the abstract live-anchor scan
-- statement:
--   The packed two-word records decode to exactly the live references of the original frozen block in original ordinal order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_42.hex_73.Def_DynApproxIdx_Main_NativeFrozenScanMeaning

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFrozenScanMeaning

theorem native_frozen_scan_matches_compaction : NativeFrozenScanMeaning.Spec := by sorry
end DynApproxIdx.Main
