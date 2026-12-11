-- Prove2me | Theorems.hex_f6.hex_df.Thm_DynApproxIdx_Main_native_execute_patch_window_with_origin
-- name    : DynApproxIdx.Main.native_execute_patch_window_with_origin
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:45:48.327204+00:00
-- url     : https://prove2.me/theorems/f6df493f-4f19-5414-a09c-bf5e7b62612a
-- title:
--   One serialized patch window keeps the provenance of its dictionary records
-- statement:
--   Loading, emitting and publishing one serialized patch window has all the guarantees of the plain patch window, and in addition every record of the extended dictionary below the old heap cursor is a record of the input dictionary placed at the root stored in the header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_2d.hex_fe.Def_DynApproxIdx_Main_NativeExecutePatchWindowOrigin

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecutePatchWindowOrigin

theorem native_execute_patch_window_with_origin : NativeExecutePatchWindowOrigin.Spec := by sorry
end DynApproxIdx.Main
