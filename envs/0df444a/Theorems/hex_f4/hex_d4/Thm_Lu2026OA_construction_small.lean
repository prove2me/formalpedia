-- Prove2me | Theorems.hex_f4.hex_d4.Thm_Lu2026OA_construction_small
-- name    : Lu2026OA.construction_small
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:33.81898+00:00
-- url     : https://prove2.me/theorems/f4d48929-a58a-505d-8923-fed6159dfa61
-- title:
--   Construction 3.4 is admissible for s = 5, 7, 11, 13, 17, 19, 23, 25
-- statement:
--   The set L of Construction 3.4 is admissible for s = 5, 7, 11, 13, 17, 19, 23 and 25 (v = 15 to 75).
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Construction 3.4

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem construction_small :
    IsAdmissible (Lset 5) ∧ IsAdmissible (Lset 7) ∧ IsAdmissible (Lset 11) ∧
      IsAdmissible (Lset 13) ∧ IsAdmissible (Lset 17) ∧ IsAdmissible (Lset 19) ∧
      IsAdmissible (Lset 23) ∧ IsAdmissible (Lset 25) := by
  sorry

end Lu2026OA
