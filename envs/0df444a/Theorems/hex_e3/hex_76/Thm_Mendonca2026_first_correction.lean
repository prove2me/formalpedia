-- Prove2me | Theorems.hex_e3.hex_76.Thm_Mendonca2026_first_correction
-- name    : Mendonca2026.first_correction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:36:32.779585+00:00
-- url     : https://prove2.me/theorems/e376350d-2220-5285-9875-7d1b394f6b01
-- title:
--   Corollary 1: at defect j = q the arity-q count exceeds the stable count by exactly one
-- statement:
--   For q >= 2 and N >= 2, A q N q = A (q + 1) N q + 1. Here A (q + 1) N q is the stable value C_q(N - 1), so this is A_N^(q)(q) = C_q(N - 1) + 1.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Corollary 1

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem first_correction (q N : ℕ) (hq : 2 ≤ q) (hN : 2 ≤ N) :
    A q N q = A (q + 1) N q + 1 := by
  sorry

end Mendonca2026
