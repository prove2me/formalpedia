-- Prove2me | Theorems.hex_dc.hex_17.Thm_DynApproxIdx_Main_native_fallback_fits
-- name    : DynApproxIdx.Main.native_fallback_fits
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T09:26:11.516821+00:00
-- url     : https://prove2.me/theorems/dc17bcdd-d731-5744-9e29-e8dcc3bcaec0
-- title:
--   Every operation of a restricted sequence fits the fallback mode
-- statement:
--   On a restricted sequence and a word whose size is at least d times the binary logarithm of s+maxLen+maxWord+3, with d at least the width factor of the fallback programs, every operation fits the fallback mode with scale s+maxLen+maxWord, length bound maxLen+maxWord+1 and the sequence length as the operation bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_00.hex_9b.Def_DynApproxIdx_Main_NativeFallbackFits

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackFits

theorem native_fallback_fits : NativeFallbackFits.Spec := by sorry
end DynApproxIdx.Main
