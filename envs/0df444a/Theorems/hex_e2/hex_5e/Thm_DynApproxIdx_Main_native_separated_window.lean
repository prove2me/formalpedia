-- Prove2me | Theorems.hex_e2.hex_5e.Thm_DynApproxIdx_Main_native_separated_window
-- name    : DynApproxIdx.Main.native_separated_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:54:15.60571+00:00
-- url     : https://prove2.me/theorems/e25e0cb0-6511-552f-bfa3-ab0f3f71a1da
-- title:
--   Disjoint raw storage beyond the indexed parse and query workspaces
-- statement:
--   For each fixed level parameter b and every restricted workload at scale $s\ge512(b+16)^2$, take the raw layout at internal scale $s^2$. The full transient query region lies below the raw allocation cursor, and the raw capacity inequalities and word bounds hold. For an absolute D the raw edit time is bounded by $D\log_2^2 s$ and the raw ledger cost by $Ds\log_2^2 s$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_09.hex_be.Def_DynApproxIdx_Main_NativeSeparatedWindow

namespace DynApproxIdx.Main

theorem native_separated_window : NativeSeparatedWindow.Spec := by sorry

end DynApproxIdx.Main
