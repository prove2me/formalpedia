-- Prove2me | Theorems.hex_de.hex_79.Thm_P2M_BN_schur_inv___3d332eeed3b6
-- name    : P2M_BN_schur_inv___3d332eeed3b6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:11.387135+00:00
-- url     : https://prove2.me/theorems/de791dbf-ec30-5271-963a-9758b1431a1f
-- title:
--   P2 M BN schur inv   3d332eeed3b6: P2 M BN schur inv   3d332eeed3b6
-- statement:
--   The P2 M BN schur inv   3d332eeed3b6 construction uses the P2 M BN schur inv   3d332eeed3b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L165-L170
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L165-L170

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

theorem P2M_BN_schur_inv___3d332eeed3b6 (hq : ∀ i, 0 < q i) (i j : Fin 2) :
    (𝒜 t q)⁻¹ i.castSucc j.castSucc -
        (𝒜 t q)⁻¹ i.castSucc 2 * (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2 =
      ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ i j := by sorry

alias «BN».«schur_inv_𝒜» := P2M_BN_schur_inv___3d332eeed3b6
