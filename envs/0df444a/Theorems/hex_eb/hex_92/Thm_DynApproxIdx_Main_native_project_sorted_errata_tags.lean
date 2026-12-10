-- Prove2me | Theorems.hex_eb.hex_92.Thm_DynApproxIdx_Main_native_project_sorted_errata_tags
-- name    : DynApproxIdx.Main.native_project_sorted_errata_tags
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:36:02.791011+00:00
-- url     : https://prove2.me/theorems/eb920ec3-d705-574d-87ba-759651c357a7
-- title:
--   Read a sorted rank array into a contiguous tag array
-- statement:
--   The RAM projects the stored numerical tag at each rank into a separate contiguous array while preserving both inputs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_a4.Def_DynApproxIdx_Main_NativeTagProjection

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeTagProjection

theorem native_project_sorted_errata_tags : NativeTagProjection.Spec := by sorry
end DynApproxIdx.Main
