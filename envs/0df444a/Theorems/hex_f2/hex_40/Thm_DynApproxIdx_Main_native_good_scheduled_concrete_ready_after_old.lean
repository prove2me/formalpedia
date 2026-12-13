-- Prove2me | Theorems.hex_f2.hex_40.Thm_DynApproxIdx_Main_native_good_scheduled_concrete_ready_after_old
-- name    : DynApproxIdx.Main.native_good_scheduled_concrete_ready_after_old
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T10:23:21.312489+00:00
-- url     : https://prove2.me/theorems/f24080b3-fcda-5a4f-9af0-8a134444c889
-- title:
--   Scheduled concrete new-window readiness
-- statement:
--   For a phase-adjusted scheduled edit layer, if the emitted plan matches its old and new window data and the new-window loader and semantic checks hold after the old publication, then the new window is ready in the published packed table. The already-proved old-start capacity bound also leaves room for the scheduled new compiler charge, with the bank separation guarantee.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window readiness lemma for Theorem 1.1.

import Definitions.hex_88.hex_c0.Def_DynApproxIdx_Main_NativeGoodScheduledConcreteReadyAfterOld
import Theorems.hex_3c.hex_63.Thm_DynApproxIdx_Main_native_good_scheduled_old_start_capacity

namespace DynApproxIdx.Main
open NativeGoodScheduledConcreteReadyAfterOld NativeGoodScheduledOldStartCapacity NativeExecuteEditLayer NativeExecutePatchPair NativeGoodFallbackPatchBankWindow NativeNumericBatch OrderedNameTable NumericParsePass NativePatchEmission NativeNumericFormation

theorem native_good_scheduled_concrete_ready_after_old : NativeGoodScheduledConcreteReadyAfterOld.Spec := by sorry
end DynApproxIdx.Main
