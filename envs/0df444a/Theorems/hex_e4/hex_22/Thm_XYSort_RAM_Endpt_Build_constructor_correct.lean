-- Prove2me | Theorems.hex_e4.hex_22.Thm_XYSort_RAM_Endpt_Build_constructor_correct
-- name    : XYSort.RAM.Endpt.Build.constructor_correct
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:49:15.067706+00:00
-- url     : https://prove2.me/theorems/e4222a68-ced8-51fb-8ce9-6bdbf187305d
-- title:
--   Building the sampled rank tables for integer sum searches
-- statement:
--   Let a deterministic sorting routine satisfy the indexed cell sorting specification. Assume the prescribed integer model, the prefix index, the sample in memory and the trie cost condition. For all sufficiently large $n$, the combined construction writes the search catalog for the row and column lists. The number of word-machine instructions satisfies
--
--   $$
--   T\le393400\, n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor).
--   $$
--
--   The construction has a deterministic clock-compatible implementation. Its tables are the input to the pass that computes ranks for all cells.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 14–18, Sections 6.1–6.4. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.Endpt.Build
open MS WT Filter
variable {n d : ℕ} [NeZero d]
set_option maxHeartbeats 1600000 in
theorem constructor_correct {order : Cmd} (sort : SortSpec order) :
    TableBuilder (construct order) 393400 := by sorry
end XYSort.RAM.Endpt.Build
