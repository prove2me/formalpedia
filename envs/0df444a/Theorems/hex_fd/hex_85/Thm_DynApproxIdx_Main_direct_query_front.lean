-- Prove2me | Theorems.hex_fd.hex_85.Thm_DynApproxIdx_Main_direct_query_front
-- name    : DynApproxIdx.Main.direct_query_front
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:29:39.577094+00:00
-- url     : https://prove2.me/theorems/fd853478-5e7a-5395-a3c1-e9a2eace205b
-- title:
--   One native word-RAM dispatch stage solves every short and oversize Hamming and edit query
-- statement:
--   The 34-instruction query front end works in any containing DynBrooks RAM, on any tape. It preserves the saved kind, text length, and error budget. For a direct query with m pattern letters and q answers it reaches the continuation within 30+4(m+q) instructions and appends exactly a correct answer. All surplus input is preserved. For a residual query it branches with the entire pattern unread and its length available in a register. No intermediate state blocks at an empty read. Throughout the run it preserves the coin cursor and all preexisting memory beyond its scratch registers, with at most ten additional nonzero cells. The length and counters only need to fit below half of the unsigned word range.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Query algorithm, p. 46 (PDF p. 48), lines 1881–91. Native integer-alphabet query front end for the online word-RAM formalization.

import Definitions.hex_d3.hex_3b.Def_DynApproxIdx_Main_DirectQueryFront

namespace DynApproxIdx.Main

theorem direct_query_front : DirectQueryFrontSpec := by sorry

end DynApproxIdx.Main
