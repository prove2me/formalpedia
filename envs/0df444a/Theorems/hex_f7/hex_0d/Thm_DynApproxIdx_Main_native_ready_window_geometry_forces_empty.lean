-- Prove2me | Theorems.hex_f7.hex_0d.Thm_DynApproxIdx_Main_native_ready_window_geometry_forces_empty
-- name    : DynApproxIdx.Main.native_ready_window_geometry_forces_empty
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:28:18.238989+00:00
-- url     : https://prove2.me/theorems/f70d1498-cc31-561b-b97e-b45b97bafb87
-- title:
--   The current prepared-window capacity geometry permits only an empty narrowed payload
-- statement:
--   If a new patch window satisfies the load-ready contract, and its source and limit are the prepared values obtained by subtracting three words per lower boundary token and adding three words per payload and upper boundary token, then the narrowed payload must have length zero. The load-ready contract reserves nine words per narrowed symbol between the source and limit, while these prepared endpoints leave only three words per symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived directly from NativePatchWindowLoad.Input.capacity and the prepared source and limit equations used by the new-window span bridge.

import Definitions.hex_68.hex_2f.Def_DynApproxIdx_Main_NativeReadyWindowGeometryForcesEmpty

namespace DynApproxIdx.Main
open NativeExecutePatchPair NativePatchWindowLoad NativeRunBoundaries NativeReadyWindowGeometryForcesEmpty

theorem native_ready_window_geometry_forces_empty : NativeReadyWindowGeometryForcesEmpty.Spec := by sorry
end DynApproxIdx.Main
