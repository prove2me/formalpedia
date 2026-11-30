-- Prove2me | Theorems.hex_f8.hex_12.Thm_P2M_BN___posDef_f3830e1e55b4
-- name    : P2M_BN___posDef_f3830e1e55b4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:24.377058+00:00
-- url     : https://prove2.me/theorems/f812e957-9776-50d0-a396-6ee0893094a1
-- title:
--   P2 M BN   pos Def f3830e1e55b4: P2 M BN   pos Def f3830e1e55b4
-- statement:
--   `𝒜` is positive definite: the identity is PD and each summand is PSD.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L74-L78
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L74-L78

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

theorem P2M_BN___posDef_f3830e1e55b4 (hq : ∀ i, 0 < q i) : (𝒜 t q).PosDef := by sorry

alias «BN».«𝒜_posDef» := P2M_BN___posDef_f3830e1e55b4
