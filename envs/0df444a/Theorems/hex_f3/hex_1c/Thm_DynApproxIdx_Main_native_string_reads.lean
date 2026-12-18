-- Prove2me | Theorems.hex_f3.hex_1c.Thm_DynApproxIdx_Main_native_string_reads
-- name    : DynApproxIdx.Main.native_string_reads
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:53:05.5804+00:00
-- url     : https://prove2.me/theorems/f31c0d4f-2e7d-50d3-aeab-41dd6eb1c088
-- title:
--   Native length and letter calls on a resolved string
-- statement:
--   For an immutable substring with resolved length and data addresses and a zero sentinel, a single RAM load returns the length and an address addition followed by a load returns the indicated letter for a clipped offset. The returned word agrees with the corresponding static errata oracle step even for out-of-range positions. Only register 22 changes, at most one extra cell is live, and no prefix blocks.
-- source:
--   Derived interface lemma for Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, Section 7. Lean contracts NativePersistentLCE and StaticErrataOracleIndex.

import Definitions.hex_4e.hex_43.Def_DynApproxIdx_Main_NativeStringCalls

theorem DynApproxIdx.Main.native_string_reads : DynApproxIdx.Main.NativeStringCalls.Letters := by sorry
