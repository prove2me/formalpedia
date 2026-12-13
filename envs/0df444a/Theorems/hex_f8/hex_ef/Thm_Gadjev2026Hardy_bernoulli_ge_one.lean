-- Prove2me | Theorems.hex_f8.hex_ef.Thm_Gadjev2026Hardy_bernoulli_ge_one
-- name    : Gadjev2026Hardy.bernoulli_ge_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:32.010873+00:00
-- url     : https://prove2.me/theorems/f8efdfa4-222f-575f-b989-7b89a04fe0f7
-- title:
--   Bernoulli bound (1-x)^alpha <= 1 - alpha x/(1 + (alpha-1)x) for alpha >= 1
-- statement:
--   For alpha >= 1 and 0 <= x < 1, (1-x)^alpha <= 1 - alpha x/(1 + (alpha-1) x).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Proof of Lemma 2.7

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem bernoulli_ge_one {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hα : 1 ≤ α) :
    (1 - x) ^ α ≤ 1 - α * x / (1 + (α - 1) * x) := by
  sorry

end Gadjev2026Hardy
