-- Prove2me | Theorems.hex_f1.hex_26.Thm_P2M_BN___isUnit_a95a6e36eb65
-- name    : P2M_BN___isUnit_a95a6e36eb65
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:38:35.971942+00:00
-- url     : https://prove2.me/theorems/f126b2ef-01ed-597e-a000-6271f7f9800e
-- title:
--   P2 M BN   is Unit a95a6e36eb65: P2 M BN   is Unit a95a6e36eb65
-- statement:
--   Positive definite matrices are invertible.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L81-L82
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L81-L82

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___isUnit_a95a6e36eb65 (hq : ∀ i, 0 < q i) : IsUnit (𝒜 t q) := by sorry

alias «BN».«𝒜_isUnit» := P2M_BN___isUnit_a95a6e36eb65
