-- Prove2me | Theorems.hex_df.hex_f6.Thm_BN_M_mulVec_one
-- name    : BN.M_mulVec_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:16:16.815784+00:00
-- url     : https://prove2.me/theorems/dff694c6-8b20-5853-85d7-4983878286b1
-- title:
--   BN: M mul Vec one
-- statement:
--   Each Laplacian annihilates the all-ones vector, so `M X` and `X ⊙ X` have
--   the same row sums.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L189-L194
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L189-L194

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section

theorem BN.M_mulVec_one (X : Matrix n n ℝ) :
    M X *ᵥ (1 : n → ℝ) = (X ⊙ X) *ᵥ (1 : n → ℝ) := by sorry
