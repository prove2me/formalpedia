-- Prove2me | Theorems.hex_f5.hex_87.Thm_DynApproxIdx_Main_native_preserve_query_base_ingress_image
-- name    : DynApproxIdx.Main.native_preserve_query_base_ingress_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:53:33.695978+00:00
-- url     : https://prove2.me/theorems/f587cf5b-0880-5791-98c0-a3b7849fce00
-- title:
--   Keep the actual named query base descriptors and radix
-- statement:
--   The native base builder retains the temporary radix, raw pattern words and exact packed letter descriptors alongside the real tree and dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b6.hex_97.Def_DynApproxIdx_Main_NativeQueryBaseImage

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryBaseImage

theorem native_preserve_query_base_ingress_image : NativeQueryBaseImage.Build ∧ NativeQueryBaseImage.Prepare := by sorry
end DynApproxIdx.Main
