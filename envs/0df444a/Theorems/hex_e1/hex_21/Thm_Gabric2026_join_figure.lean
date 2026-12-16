-- Prove2me | Theorems.hex_e1.hex_21.Thm_Gabric2026_join_figure
-- name    : Gabric2026.join_figure
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:57:51.490608+00:00
-- url     : https://prove2.me/theorems/e12169ea-7d58-526b-bfb0-f754d3888dd5
-- title:
--   Figure 1: J(0011, 0101) = 000101011011
-- statement:
--   The join of 0011 and 0101 is 000101011011.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Figure 1

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem join_figure : join [0, 0, 1, 1] [0, 1, 0, 1] = [0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  sorry

end Gabric2026
