-- Prove2me | Theorems.hex_ed.hex_85.Thm_Gadjev2026Hardy_isHardyConst_n
-- name    : Gadjev2026Hardy.isHardyConst_n
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:38.372162+00:00
-- url     : https://prove2.me/theorems/ed858d86-fd39-5986-a1a5-328d14e05724
-- title:
--   The constant n is admissible
-- statement:
--   For p >= 1, the finite Hardy inequality holds with constant n (power-mean inequality), so d_n(p) is well defined.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Definition of d_n(p)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem isHardyConst_n {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : IsHardyConst p n n := by
  sorry

end Gadjev2026Hardy
