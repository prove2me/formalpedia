-- Prove2me | Theorems.hex_dd.hex_53.Thm_Stein2026BC_theorem_4
-- name    : Stein2026BC.theorem_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:00.684197+00:00
-- url     : https://prove2.me/theorems/dd53581d-c64a-50fc-8d7b-6970f0e3d901
-- title:
--   Theorem 4: Stay on Success with a Blackwell-Cover tie-break
-- statement:
--   Stay on Success whose tie is broken by a Theorem 1 guess succeeds with probability (1/2)(a^2 + (1-b)^2 + (a(1-a) + b(1-b))(1 + a - b)).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Theorem 4

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem theorem_4 (a b : ℝ) :
    stay a b (bc a b) =
      (1 / 2) * (a ^ 2 + (1 - b) ^ 2 + (a * (1 - a) + b * (1 - b)) * (1 + a - b)) := by
  sorry

end Stein2026BC
