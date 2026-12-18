-- Prove2me | Theorems.hex_e0.hex_16.Thm_DynApproxIdx_Main_native_persistent_lce
-- name    : DynApproxIdx.Main.native_persistent_lce
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:52:41.506348+00:00
-- url     : https://prove2.me/theorems/e016aac7-046b-5a4f-9020-ffb2b99b4845
-- title:
--   Persistent LCE in source and physical machine semantics
-- statement:
--   The native persistent LCE command satisfies both the bounded source semantics and the compiled machine specification under their directory, input and word-size conditions.
-- source:
--   Native command correctness for Dynamic Approximate Text Indexing.

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE

theorem DynApproxIdx.Main.native_persistent_lce : DynApproxIdx.Main.NativePersistentLCE.Natural ∧ DynApproxIdx.Main.NativePersistentLCE.Physical := by sorry
