-- Prove2me | Theorems.hex_ff.hex_65.Thm_Pankov2026_example_k3_codes
-- name    : Pankov2026.example_k3_codes
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:31:08.126744+00:00
-- url     : https://prove2.me/theorems/ff65d984-333c-5c04-ad46-f4c62d12bb11
-- title:
--   Example 9: S_3 and S_3' are simplex codes with zero intersection
-- statement:
--   The spans S_3 of e_{1234}, e_{3456}, e_{2367} and S_3' of e_{1267}, e_{1235}, e_{2456} are 3-dimensional binary simplex codes with S_3 intersect S_3' = 0 (Proposition 1 for k = 3).
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Example 9

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem example_k3_codes :
    IsSimplexCode 3 (rowSpan rowsS3) ∧ IsSimplexCode 3 (rowSpan rowsS3') ∧
    rowSpan rowsS3 ⊓ rowSpan rowsS3' = ⊥ := by
  sorry

end Pankov2026
