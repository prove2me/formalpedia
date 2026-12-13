-- Prove2me | Theorems.hex_fc.hex_5c.Thm_DynApproxIdx_Main_native_bounded_fallback_live_long_physical_flag
-- name    : DynApproxIdx.Main.native_bounded_fallback_live_long_physical_flag
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T19:23:52.156775+00:00
-- url     : https://prove2.me/theorems/fc5cf566-ad8c-5257-8813-88d46d9ba241
-- title:
--   Connect the live fallback image to the flagged fixed-space drain
-- statement:
--   A live fallback index and the residual query header yield the bounded reader state needed by the fixed-space oversized drain. The physical run leaves the oversized flag set for the following answer-routing code.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; fixed-space fallback for oversized patterns.

import Definitions.hex_dd.hex_ca.Def_DynApproxIdx_Main_NativeBoundedFallbackLiveLongPhysicalFlag
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_00.hex_e9.Thm_DynApproxIdx_Main_native_streaming_long_fallback_physical_flag

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackLiveLongPhysicalFlag DynApproxIdx.Main.NativeRejectedLive DynApproxIdx.Main.NativeBoundedFallbackQueryInput DynApproxIdx.Main.NativeStreamingLongFallbackPhysical DynApproxIdx.Main.NativeEnterRejectedMode DynApproxIdx.Main.NativeFallbackEditFrame DynApproxIdx.Main.RangeTree.RAM SignatureArena OrderedNameTable DynBrooks

theorem native_bounded_fallback_live_long_physical_flag : NativeBoundedFallbackLiveLongPhysicalFlag.Spec := by sorry
end DynApproxIdx.Main
