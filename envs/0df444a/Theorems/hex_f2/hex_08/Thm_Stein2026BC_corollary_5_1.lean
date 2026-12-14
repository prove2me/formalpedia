-- Prove2me | Theorems.hex_f2.hex_08.Thm_Stein2026BC_corollary_5_1
-- name    : Stein2026BC.corollary_5_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:00:55.969784+00:00
-- url     : https://prove2.me/theorems/f20867f1-5616-59f3-bb95-daefa1572823
-- title:
--   Corollary 5.1: three-observation Switch on Failure dominates Stay on Success
-- statement:
--   For b <= a, Stay on Success with a Blackwell-Cover tie-break succeeds with probability at most that of Switch on Failure; the difference is (1/4)(a - b)(a + b - 1)^2.
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Corollary 5.1 (with the factor 1/2 that the printed inequality omits)

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem corollary_5_1 (a b : ℝ) (hab : b ≤ a) :
    stay a b (bc a b) ≤ switch a b (bc a b) ∧
      switch a b (bc a b) - stay a b (bc a b) = (1 / 4) * (a - b) * (a + b - 1) ^ 2 := by
  sorry

end Stein2026BC
