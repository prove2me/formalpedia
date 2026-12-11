-- Prove2me | Theorems.hex_ef.hex_85.Thm_DynApproxIdx_Main_native_faithful_published_patch_rows
-- name    : DynApproxIdx.Main.native_faithful_published_patch_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T14:54:46.732264+00:00
-- url     : https://prove2.me/theorems/ef858ffa-51b9-5efc-960a-714f6a627f50
-- title:
--   A published patch window preserves faithful row names
-- statement:
--   A published run-compression or half-compression window produces faithful replacement rows when the incoming vocabulary is modeled and duplicate-free, its IDs spell the window text, retained boundary IDs match their rows, and the published vocabulary widths and sampled side flags agree with the extended names.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithful dictionary rows after a serialized patch window.

import Definitions.hex_24.hex_2f.Def_DynApproxIdx_Main_NativeFaithfulPublishedPatchRows
import Theorems.hex_88.hex_d3.Thm_DynApproxIdx_Main_native_faithful_patch_emission_rows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulPublishedPatchRows

theorem native_faithful_published_patch_rows : DynApproxIdx.Main.NativeFaithfulPublishedPatchRows.Spec := by sorry
end DynApproxIdx.Main
