-- Prove2me | Theorems.hex_fc.hex_a8.Thm_DynApproxIdx_Main_native_bind_exact_fallback_to_stored_pattern
-- name    : DynApproxIdx.Main.native_bind_exact_fallback_to_stored_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:53:18.954004+00:00
-- url     : https://prove2.me/theorems/fca820a5-e67d-551c-9cb3-a3a7dbe3c823
-- title:
--   Bind exact fallback to a query pattern already consumed from the input
-- statement:
--   The native command reloads the snapshot controls and decodes the query arguments while using the resident raw pattern. It leaves the remaining input untouched.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1d.hex_0e.Def_DynApproxIdx_Main_NativeStoredFallbackArguments

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeStoredFallbackArguments

theorem native_bind_exact_fallback_to_stored_pattern : NativeStoredFallbackArguments.Spec := by sorry
end DynApproxIdx.Main
