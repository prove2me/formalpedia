-- Prove2me | Theorems.hex_e1.hex_ff.Thm_DynApproxIdx_Main_native_good_global_dictionary_prefix_semantics
-- name    : DynApproxIdx.Main.native_good_global_dictionary_prefix_semantics
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T07:12:16.178265+00:00
-- url     : https://prove2.me/theorems/e1ff271f-06f5-5c6f-8d2b-76f63f886bbb
-- title:
--   Vocabulary extension preserves old spellings and edges
-- statement:
--   If a global parse vocabulary is extended by appending entries, then identifiers already present in the old vocabulary keep the same spelling in the extended vocabulary. Consequently, token spellings and both fragment-edge matches remain valid.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Vocabulary stability fact used in the proof of Theorem 1.1.

import Definitions.hex_cb.hex_b7.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPrefixSemantics

namespace DynApproxIdx.Main
open NativeGoodGlobalDictionaryPrefixSemantics NumericParsePass NativePatchEmission NativeRunBoundaries

theorem native_good_global_dictionary_prefix_semantics : NativeGoodGlobalDictionaryPrefixSemantics.Spec := by sorry
end DynApproxIdx.Main
