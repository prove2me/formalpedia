-- Prove2me | Theorems.hex_fb.hex_05.Thm_DynApproxIdx_Main_native_good_combined_text_image
-- name    : DynApproxIdx.Main.native_good_combined_text_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T08:25:03.780479+00:00
-- url     : https://prove2.me/theorems/fb05ead2-7e15-508c-a8f6-e87b0a0f44ec
-- title:
--   Initialize and preserve the combined good-mode image
-- statement:
--   The good-mode persistent image can include both the existing fallback and parse hierarchy and the separate global name dictionary. Initialization provides both images together; every stable high-memory scan preserves both, including the global dictionary's root placement and reachable-record floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, §3 and Appendices A–B. Persistent-state invariant for the good mode in the proof of Theorem 1.1.

import Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage
import Theorems.hex_0d.hex_58.Thm_DynApproxIdx_Main_native_good_text_image_init
import Theorems.hex_01.hex_b5.Thm_DynApproxIdx_Main_native_good_text_image_stable
import Theorems.hex_15.hex_6e.Thm_DynApproxIdx_Main_native_good_global_dictionary_seed
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

namespace DynApproxIdx.Main
open NativeGoodCombinedTextImage NativeGoodTextImage NativeGoodGlobalDictionaryImage NativeGoodGlobalDictionarySeed NativeGoodPairedImage NativeGoodFallbackImage NativeParseLevelsNoLetter NativeParseLevelsFrame NativeParseLevels NativeDirectFixedScaleInvariant FixedScaleController DirectoryParseRepair NativeRunEditDirectory NativeSignatureReachabilityTransport SignatureArena MeasuredSpliceCompanion

theorem native_good_combined_text_image : NativeGoodCombinedTextImage.StableSpec ∧ NativeGoodCombinedTextImage.InitSpec := by sorry
end DynApproxIdx.Main
