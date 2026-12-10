-- Prove2me | Theorems.hex_fe.hex_50.Thm_DynApproxIdx_Main_native_depth_first_interval_reporting
-- name    : DynApproxIdx.Main.native_depth_first_interval_reporting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T11:17:01.936008+00:00
-- url     : https://prove2.me/theorems/fe502e4f-14d3-59c1-b550-77da28cc624f
-- title:
--   A fixed word-RAM loop reports the exact successful interval leaves in left-to-right order
-- statement:
--   Let an interval test be implemented by a bounded word-RAM routine that preserves a small reserved stack. A single fixed loop, independent of the depth or text size, tests exactly the same nonempty intervals and writes the same positions, in the same order, as recursive bisection. The stack holds at most the initial depth plus one three-word entries. With a test budget B and Q calls in the recursive trace the command count is at most 6+(B+17)Q. The linked binary preserves the caller's protected data, input and coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, occurrence-sensitive recovery by recursively testing intervals.

import Definitions.hex_1c.hex_5a.Def_DynApproxIdx_Main_NativeIntervalTraversal

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeIntervalTraversal

theorem native_depth_first_interval_reporting : TraversalSpec := by sorry
end DynApproxIdx.Main
