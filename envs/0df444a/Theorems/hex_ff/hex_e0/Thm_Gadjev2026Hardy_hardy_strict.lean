-- Prove2me | Theorems.hex_ff.hex_e0.Thm_Gadjev2026Hardy_hardy_strict
-- name    : Gadjev2026Hardy.hardy_strict
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:22.106103+00:00
-- url     : https://prove2.me/theorems/ffe0f8ed-00f8-586f-8895-4642a8bbeff7
-- title:
--   d_n(p) < (p/(p-1))^p for n >= 2
-- statement:
--   For p > 2 and n >= 2, the best constant is strictly below (p/(p-1))^p.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Remark 4.1

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem hardy_strict {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 2 ≤ n) :
    dConst p n < (p / (p - 1)) ^ p := by
  sorry

end Gadjev2026Hardy
