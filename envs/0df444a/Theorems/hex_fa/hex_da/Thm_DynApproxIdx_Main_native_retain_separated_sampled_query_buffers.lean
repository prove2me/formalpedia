-- Prove2me | Theorems.hex_fa.hex_da.Thm_DynApproxIdx_Main_native_retain_separated_sampled_query_buffers
-- name    : DynApproxIdx.Main.native_retain_separated_sampled_query_buffers
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:12:02.879979+00:00
-- url     : https://prove2.me/theorems/fada29d9-abe3-59ab-8f4c-fbc64d1f63fa
-- title:
--   Keep sampled query bits in a separate physical plane
-- statement:
--   The verified whole-pattern build preserves its named rows and side plane even when the sampler uses the lower physical work arena.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_dc.hex_8c.Def_DynApproxIdx_Main_NativeRetainSeparatedQueryLayer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRetainSeparatedQueryLayer

theorem native_retain_separated_sampled_query_buffers : NativeRetainSeparatedQueryLayer.Spec := by sorry
end DynApproxIdx.Main
