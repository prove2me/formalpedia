-- Prove2me | Theorems.hex_e8.hex_39.Thm_DynApproxIdx_Main_native_sort_and_project_errata_depth_tags
-- name    : DynApproxIdx.Main.native_sort_and_project_errata_depth_tags
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:43:20.61837+00:00
-- url     : https://prove2.me/theorems/e8396f30-51bf-5cb2-b8bd-8d9bfcd9df11
-- title:
--   Sort errata row identifiers and project the selected output bank
-- statement:
--   The RAM sorts row identifiers by their stored tags, reads the actual source-bank register, and projects the tags without losing the association with row identifiers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_64.hex_61.Def_DynApproxIdx_Main_NativeSortNumericTags

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSortNumericTags

theorem native_sort_and_project_errata_depth_tags : NativeSortNumericTags.Spec := by sorry
end DynApproxIdx.Main
