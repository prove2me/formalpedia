-- Prove2me | Theorems.hex_f3.hex_df.Thm_P2M_BN__Mat_one_zero_0a371f7dbcea
-- name    : P2M_BN__Mat_one_zero_0a371f7dbcea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:59.31164+00:00
-- url     : https://prove2.me/theorems/f3df9070-3c4b-5d3a-999e-25a4c86ec402
-- title:
--   P2 M BN  Mat one zero 0a371f7dbcea: P2 M BN  Mat one zero 0a371f7dbcea
-- statement:
--   The P2 M BN  Mat one zero 0a371f7dbcea construction uses the P2 M BN  Mat one zero 0a371f7dbcea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L183-L189
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L183-L189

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

theorem P2M_BN__Mat_one_zero_0a371f7dbcea (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 1 0 = -Real.sqrt 2 * m t q 1 * (γ + a0 t q) / γ := by sorry

alias «BN».«𝒦Mat_one_zero» := P2M_BN__Mat_one_zero_0a371f7dbcea
