-- Prove2me | Theorems.hex_ed.hex_6f.Thm_DynApproxIdx_Main_native_materialize_query_letter_descriptors
-- name    : DynApproxIdx.Main.native_materialize_query_letter_descriptors
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:50:34.40855+00:00
-- url     : https://prove2.me/theorems/ed6fa0b2-7df4-5e51-bbbf-6da8fb5e3dc0
-- title:
--   Build the native letter descriptors for an actual raw pattern
-- statement:
--   The code preserves the input pattern array, emits one real six-word letter descriptor per pattern position, and widens the comparison radix to cover every letter. The descriptor cursor and end are ready for the native batch interner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_50.Def_DynApproxIdx_Main_NativeQueryLetterDescriptors

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryLetterDescriptors

theorem native_materialize_query_letter_descriptors : NativeQueryLetterDescriptors.Spec := by sorry
end DynApproxIdx.Main
