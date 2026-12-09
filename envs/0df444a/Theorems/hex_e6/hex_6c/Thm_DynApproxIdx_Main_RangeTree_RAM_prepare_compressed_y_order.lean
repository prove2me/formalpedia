-- Prove2me | Theorems.hex_e6.hex_6c.Thm_DynApproxIdx_Main_RangeTree_RAM_prepare_compressed_y_order
-- name    : DynApproxIdx.Main.RangeTree.RAM.prepare_compressed_y_order
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:11:22.473179+00:00
-- url     : https://prove2.me/theorems/e66cb4c8-ce74-5f0e-bce0-260f37290ded
-- title:
--   Compute the compressed y-order of the original points
-- statement:
--   For $n$ original points in primary x-order, sort their x-ranks stably by original y-coordinate and retain the inverse primary order and the original coordinates. The scan positions give integer y-ranks in $[0,n)$. The bounded RAM execution takes $O((n+1)\log(n+2))$ source steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem prepare_compressed_y_order : YSetupTrace := by sorry
end DynApproxIdx.Main.RangeTree.RAM
