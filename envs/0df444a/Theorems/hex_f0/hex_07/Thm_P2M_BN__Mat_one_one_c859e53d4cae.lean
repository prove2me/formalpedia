-- Prove2me | Theorems.hex_f0.hex_07.Thm_P2M_BN__Mat_one_one_c859e53d4cae
-- name    : P2M_BN__Mat_one_one_c859e53d4cae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:21.21405+00:00
-- url     : https://prove2.me/theorems/f007b2cb-c26a-4c18-9732-8fc1ad99f145
-- title:
--   P2 M BN  Mat one one c859e53d4cae: P2 M BN  Mat one one c859e53d4cae
-- statement:
--   The P2 M BN  Mat one one c859e53d4cae construction uses the P2 M BN  Mat one one c859e53d4cae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L199-L205
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L199-L205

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

theorem P2M_BN__Mat_one_one_c859e53d4cae (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 1 1 = 1 + 2 * m t q 2 + 2 * m t q 1 ^ 2 / γ := by sorry

alias «BN».«𝒦Mat_one_one» := P2M_BN__Mat_one_one_c859e53d4cae
