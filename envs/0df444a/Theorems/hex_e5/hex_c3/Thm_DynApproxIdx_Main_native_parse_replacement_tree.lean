-- Prove2me | Theorems.hex_e5.hex_c3.Thm_DynApproxIdx_Main_native_parse_replacement_tree
-- name    : DynApproxIdx.Main.native_parse_replacement_tree
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:17:04.378814+00:00
-- url     : https://prove2.me/theorems/e5c3c5d8-0869-5ea9-aff9-ebecccfc7690
-- title:
--   Compact local parse records yield the exact balanced replacement tree on the native word RAM
-- statement:
--   The word RAM converts the consecutive six-word records emitted by a local parsing pass into a balanced, persistent replacement tree. Its leaves contain the previously interned token IDs, a bit for the next half-pass, and the factors of the raw width. Power records retain their multiplicities. With m output tokens the routine uses O(m log²(m+2)) instructions and allocated words. Every address reachable from the resulting tree is newly allocated, and its relabelling is exactly the symbolic replacement used in the parse-level edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, local updates to the dynamic recompression hierarchy.

import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeReplacementTree

theorem native_parse_replacement_tree : NativeReplacementTreeSpec ∧ ReplacementSpellingSpec := by sorry
end DynApproxIdx.Main
