-- Prove2me | Theorems.hex_f2.hex_e7.Thm_P2M_BN__Mat01_inv_ratio_3a34e7f3b1c0
-- name    : P2M_BN__Mat01_inv_ratio_3a34e7f3b1c0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:02.318245+00:00
-- url     : https://prove2.me/theorems/f2e7044b-dd27-4983-a4b6-d0e9b5cbdb69
-- title:
--   P2 M BN  Mat01 inv ratio 3a34e7f3b1c0: P2 M BN  Mat01 inv ratio 3a34e7f3b1c0
-- statement:
--   The P2 M BN  Mat01 inv ratio 3a34e7f3b1c0 construction uses the P2 M BN  Mat01 inv ratio 3a34e7f3b1c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L240-L247
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L240-L247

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

theorem P2M_BN__Mat01_inv_ratio_3a34e7f3b1c0 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 /
        ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 =
      Real.sqrt 2 * m t q 1 / a0 t q := by sorry

alias «BN».«𝒦Mat01_inv_ratio» := P2M_BN__Mat01_inv_ratio_3a34e7f3b1c0
