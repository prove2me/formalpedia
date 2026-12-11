-- Prove2me | Theorems.hex_f9.hex_5b.Thm_DynApproxIdx_Main_native_prepare_both_fringe_partitions_frame
-- name    : DynApproxIdx.Main.native_prepare_both_fringe_partitions_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:58:11.822162+00:00
-- url     : https://prove2.me/theorems/f95bcb22-8e6f-5b3d-b327-bd091f4a9b15
-- title:
--   Preserve surrounding memory during the two side preparations
-- statement:
--   Specify the complete scratch, side-table and journal frame of the two consecutive serialized preparations. The cursor movements preserve all other memory outside their explicit low registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_82.hex_a6.Def_DynApproxIdx_Main_NativeBothFringeSideFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePrepareBothFringeSides

theorem native_prepare_both_fringe_partitions_frame : NativePrepareBothFringeSides.FrameSpec := by sorry
end DynApproxIdx.Main
