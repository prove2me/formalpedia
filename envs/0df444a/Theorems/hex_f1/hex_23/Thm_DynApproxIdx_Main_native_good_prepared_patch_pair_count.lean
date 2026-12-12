-- Prove2me | Theorems.hex_f1.hex_23.Thm_DynApproxIdx_Main_native_good_prepared_patch_pair_count
-- name    : DynApproxIdx.Main.native_good_prepared_patch_pair_count
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T19:48:15.206693+00:00
-- url     : https://prove2.me/theorems/f123e895-f990-5194-888b-2508dabc4266
-- title:
--   Both patch sides have a combined levelwise row bound
-- statement:
--   If physical old-side and new-side rows at every parse level decode to their scheduled patches, their combined total over all active levels is bounded by the hierarchy height multiplied by the total initial edit-window length plus four times that height.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the accepted NativeGoodPreparedPatchScheduleBounds theorem, which provides the old and new replacement-window bounds at every parse level.

import Definitions.hex_d9.hex_34.Def_DynApproxIdx_Main_NativeGoodPreparedPatchPairCount

namespace DynApproxIdx.Main
open NativeGoodPreparedPatchPairCount NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodPairedImage NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule NativeNumericFormation NativeReplacementTree OrderedNameTable

theorem native_good_prepared_patch_pair_count : DynApproxIdx.Main.NativeGoodPreparedPatchPairCount.Spec := by sorry
end DynApproxIdx.Main
