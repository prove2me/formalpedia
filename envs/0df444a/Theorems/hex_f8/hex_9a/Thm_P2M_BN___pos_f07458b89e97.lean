-- Prove2me | Theorems.hex_f8.hex_9a.Thm_P2M_BN___pos_f07458b89e97
-- name    : P2M_BN___pos_f07458b89e97
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:55:10.799925+00:00
-- url     : https://prove2.me/theorems/f89a84f5-3fba-4908-82f5-13f8fbeb3a34
-- title:
--   P2 M BN   pos f07458b89e97: P2 M BN   pos f07458b89e97
-- statement:
--   The P2 M BN   pos f07458b89e97 construction uses the P2 M BN   pos f07458b89e97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L173-L174
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L173-L174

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

theorem P2M_BN___pos_f07458b89e97 (hq : ∀ i, 0 < q i) : 0 < Δ t q := by sorry

alias «BN».«Δ_pos» := P2M_BN___pos_f07458b89e97
