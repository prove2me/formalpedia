-- Prove2me | Theorems.hex_f6.hex_8f.Thm_DynApproxIdx_Main_native_edit_layer_no_letter
-- name    : DynApproxIdx.Main.native_edit_layer_no_letter
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T21:47:23.992675+00:00
-- url     : https://prove2.me/theorems/f68f0c81-fabc-5d8e-a517-0e63b3421259
-- title:
--   A local parse edit preserves non-letter dictionary labels
-- statement:
--   Let a parse dictionary be a sound measured sequence whose labels are restricted to power and pair keys. Replacing a contiguous region by the emitted replacement tree preserves this restriction, because every newly built replacement entry has a power or pair label and the splice keeps the untouched prefix and suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_4b.hex_a8.Def_DynApproxIdx_Main_NativeEditLayerNoLetter

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence

theorem native_edit_layer_no_letter : NativeEditLayerNoLetter.Spec := by sorry
end DynApproxIdx.Main
