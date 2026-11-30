-- Prove2me | Theorems.hex_e3.hex_f8.Thm_BN_bilinear_complete_last
-- name    : BN.bilinear_complete_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:21:01.90917+00:00
-- url     : https://prove2.me/theorems/e3f82324-b368-52e8-90a0-f66f5957fcb2
-- title:
--   BN: bilinear complete last
-- statement:
--   Completing the square in coordinate `2` for a real symmetric `3×3` form.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L42-L55
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L42-L55

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.bilinear_complete_last (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
    (z w : Fin 3 → ℝ) (h22 : M 2 2 ≠ 0) :
    z ⬝ᵥ M *ᵥ w =
      (M *ᵥ z) 2 * (M *ᵥ w) 2 / M 2 2 +
      z 0 * w 0 * (M 0 0 - M 0 2 * M 2 0 / M 2 2) +
      z 0 * w 1 * (M 0 1 - M 0 2 * M 2 1 / M 2 2) +
      z 1 * w 0 * (M 1 0 - M 1 2 * M 2 0 / M 2 2) +
      z 1 * w 1 * (M 1 1 - M 1 2 * M 2 1 / M 2 2) := by sorry
