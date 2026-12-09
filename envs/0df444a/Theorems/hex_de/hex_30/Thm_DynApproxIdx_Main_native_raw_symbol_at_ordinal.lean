-- Prove2me | Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
-- name    : DynApproxIdx.Main.native_raw_symbol_at_ordinal
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:46:53.195268+00:00
-- url     : https://prove2.me/theorems/de30aad3-a690-5b53-8e64-e1408a41bd42
-- title:
--   Native ordinal descent returns both the canonical handle and its original numeric letter
-- statement:
--   On a source tree of binary height h, the word RAM retrieves the canonical leaf handle in at most 4h+2 command steps. One more instruction reads the original numeric alphabet word from its persistent inverse table. The timing is independent of the alphabet word, all input and output streams are preserved, and all memory outside the four named registers is framed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, ordered fragment comparisons and the level-zero terminal sequence.

import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeLetterIngress

theorem native_raw_symbol_at_ordinal : NativeOrdinalLeafSpec ∧ NativeRawOrdinalSpec := by sorry
end DynApproxIdx.Main
