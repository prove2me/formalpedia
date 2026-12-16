-- Prove2me | Theorems.hex_de.hex_77.Thm_Pankov2026_example_k3_sums
-- name    : Pankov2026.example_k3_sums
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:30:38.594731+00:00
-- url     : https://prove2.me/theorems/de77f1bf-7f07-506f-97dd-1fd5a82e5003
-- title:
--   Example 9: the sums of the basis vectors of S_3 and S_3'
-- statement:
--   x1 + x2 = e_{1,2,5,6}, x1 + x3 = e_{1,4,6,7}, x2 + x3 = e_{2,4,5,7}, x1 + x2 + x3 = e_{1,3,5,7}, y1 + y2 = e_{3,5,6,7}, y1 + y3 = e_{1,4,5,7}, y2 + y3 = e_{1,3,4,6}, y1 + y2 + y3 = e_{2,3,4,7}.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Example 9

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem example_k3_sums :
    rowsS3 0 + rowsS3 1 = vecOfList 7 [0, 1, 4, 5] ∧
    rowsS3 0 + rowsS3 2 = vecOfList 7 [0, 3, 5, 6] ∧
    rowsS3 1 + rowsS3 2 = vecOfList 7 [1, 3, 4, 6] ∧
    rowsS3 0 + rowsS3 1 + rowsS3 2 = vecOfList 7 [0, 2, 4, 6] ∧
    rowsS3' 0 + rowsS3' 1 = vecOfList 7 [2, 4, 5, 6] ∧
    rowsS3' 0 + rowsS3' 2 = vecOfList 7 [0, 3, 4, 6] ∧
    rowsS3' 1 + rowsS3' 2 = vecOfList 7 [0, 2, 3, 5] ∧
    rowsS3' 0 + rowsS3' 1 + rowsS3' 2 = vecOfList 7 [1, 2, 3, 6] := by
  sorry

end Pankov2026
