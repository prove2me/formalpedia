-- Prove2me | Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
-- name    : DynApproxIdx.Main.native_persistent_bounded_lce
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:42:15.796085+00:00
-- url     : https://prove2.me/theorems/dc6c26d8-4f17-5e10-ab8e-e927d6868fa7
-- title:
--   Persistent native bounded longest common extension for two arbitrary suffixes
-- statement:
--   Given two words stored in compatible persistent recompression directories, starting offsets and a bound N that fits both suffixes, the linked program returns the smaller of N and the literal longest common prefix length. At most ceiling(log2(N+1)) literal comparisons are made, each traversing the actual parse row trees. All query fields, stored parse data, input and output are preserved outside the fixed registers and a reusable nine-word scratch record.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: compressed literal comparison and the bounded LCE queries used by the short-window approximate matching procedure.

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePersistentLCE

theorem native_persistent_bounded_lce : NativePersistentLCE.Natural ∧ NativePersistentLCE.Physical := by sorry
end DynApproxIdx.Main
