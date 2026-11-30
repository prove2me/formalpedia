-- Prove2me | Theorems.hex_fa.hex_77.Thm_P2M_BN___01_2071474d586f
-- name    : P2M_BN___01_2071474d586f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:05.627275+00:00
-- url     : https://prove2.me/theorems/fa773b15-792b-44bb-b4be-57c54af9dedf
-- title:
--   P2 M BN   01 2071474d586f: P2 M BN   01 2071474d586f
-- statement:
--   The P2 M BN   01 2071474d586f construction uses the P2 M BN   01 2071474d586f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L137-L145
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L137-L145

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

theorem P2M_BN___01_2071474d586f : 𝒜 t q 0 1 = -Real.sqrt 2 * m t q 1 := by sorry

alias «BN».«𝒜_01» := P2M_BN___01_2071474d586f
