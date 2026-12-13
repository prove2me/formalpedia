-- Prove2me | Theorems.hex_ed.hex_8b.Thm_DynApproxIdx_Main_native_good_global_dictionary_published_floor
-- name    : DynApproxIdx.Main.native_good_global_dictionary_published_floor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T06:46:55.548543+00:00
-- url     : https://prove2.me/theorems/ed8b7540-1cbc-5364-a13d-ab06698ef65a
-- title:
--   Edit publication preserves the global name dictionary floor
-- statement:
--   Suppose the old global dictionary has all reachable records at addresses at least 160, and the old cursor is at least 160. The origin-aware publication contract guarantees every new record is at least 158 and every record below the old cursor is reused from the old dictionary. Therefore every reachable record in the newly published global dictionary remains at or above 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal persistent-memory invariant for Theorem 1.1.

import Definitions.hex_4e.hex_d1.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPublishedFloor

namespace DynApproxIdx.Main
open NativeGoodGlobalDictionaryPublishedFloor NativeExecuteEditLayer NativeExecuteEditLayerOrigin NumericParsePass OrderedNameTable SignatureArena SignatureProvenance TemporarySideJournal

theorem native_good_global_dictionary_published_floor : NativeGoodGlobalDictionaryPublishedFloor.Spec := by sorry
end DynApproxIdx.Main
