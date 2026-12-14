-- Prove2me | Theorems.hex_ec.hex_37.Thm_DynApproxIdx_Main_native_first_raw_round_trip
-- name    : DynApproxIdx.Main.native_first_raw_round_trip
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:53:39.46235+00:00
-- url     : https://prove2.me/theorems/ec37e31c-5d0c-5890-8b8c-e5ff15d9154c
-- title:
--   Physical first insertion with preservation of the indexed header
-- statement:
--   From the initialized state on the first insertion, exchange headers, run the bounded raw edit and exchange them back. The program restores all indexed heap cells below the raw allocation boundary except the fifteen saved fields. The next exchange exposes a valid singleton fallback ledger with a positive dictionary root. Time and occupied cells are bounded along the complete physical trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_01.hex_8c.Def_DynApproxIdx_Main_NativeFirstRawRoundTrip

namespace DynApproxIdx.Main

theorem native_first_raw_round_trip : NativeFirstRawRoundTrip.Spec := by sorry

end DynApproxIdx.Main
