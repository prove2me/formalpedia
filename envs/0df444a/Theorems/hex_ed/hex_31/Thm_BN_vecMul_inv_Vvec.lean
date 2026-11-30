-- Prove2me | Theorems.hex_ed.hex_31.Thm_BN_vecMul_inv_Vvec
-- name    : BN.vecMul_inv_Vvec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:02.0124+00:00
-- url     : https://prove2.me/theorems/ed31248a-64e5-5359-913d-f9dae06709d0
-- title:
--   BN: vec Mul inv Vvec
-- statement:
--   `Vᵀ 𝒜⁻¹ = e₀ᵀ`, equivalently `V ᵥ* 𝒜⁻¹ = e₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L51-L55
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L51-L55

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.vecMul_inv_Vvec (hq : ∀ i, 0 < q i) :
    Vvec t q ᵥ* (𝒜 t q)⁻¹ = Pi.single 0 1 := by sorry
