-- Prove2me | Theorems.hex_f8.hex_ab.Thm_BN_MX_z_z_of_ne
-- name    : BN.MX_z_z_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:47:25.112448+00:00
-- url     : https://prove2.me/theorems/f8ab4e81-d897-51b6-a017-98ca307fffb8
-- title:
--   BN: MX z z of ne
-- statement:
--   Off-diagonal `z`-block: `M_{ih} = sᵢ sₕ (1 + tᵢ tₕ)²` for `i ≠ h`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L392-L407
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L392-L407

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.MX_z_z_of_ne (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) {i h : Fin k}
    (hih : i ≠ h) :
    M (Xconfig s t ρ x) (idxZ i) (idxZ h) =
      s i * s h * (1 + t i * t h) ^ 2 := by sorry
