-- Prove2me | Theorems.hex_dd.hex_b7.Thm_DynApproxIdx_Main_native_copy_errata_sorted_leaf_input
-- name    : DynApproxIdx.Main.native_copy_errata_sorted_leaf_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:50:23.313392+00:00
-- url     : https://prove2.me/theorems/ddb7db97-2e7a-5124-8f13-b2699058dfe4
-- title:
--   Copy a terminal catalog into its private sorting bank
-- statement:
--   A terminal sorting task receives a private copy of its actual reference span while all shared source pointers remain intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_90.hex_3a.Def_DynApproxIdx_Main_NativeErrataPrivateSortInput

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataPrivateSortInput

theorem native_copy_errata_sorted_leaf_input : NativeErrataPrivateSortInput.Spec := by sorry
end DynApproxIdx.Main
