-- Prove2me | Theorems.hex_e4.hex_69.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_vocabulary_faithful
-- name    : DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary_faithful
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T13:37:38.25918+00:00
-- url     : https://prove2.me/theorems/e4694e37-0668-50bd-84fe-bd052fd9b3da
-- title:
--   Bounded faithful contexts provide valid edge vocabulary indices
-- statement:
--   If every identifier used in a stored parse tree is within the canonical vocabulary range and every stored tree has faithful parse contexts, then the identifiers selected at the two edit-context edges point to entries in that vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal compiler-readiness invariant for the fixed-scale dynamic parse hierarchy.

import Definitions.hex_e7.hex_23.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFaithful

namespace DynApproxIdx.Main
open NativeGoodPreparedContextEdgeVocabularyFaithful

theorem native_good_prepared_context_edge_vocabulary_faithful : NativeGoodPreparedContextEdgeVocabularyFaithful.Spec := by sorry
end DynApproxIdx.Main
