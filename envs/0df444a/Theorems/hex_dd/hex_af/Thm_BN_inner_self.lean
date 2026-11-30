-- Prove2me | Theorems.hex_dd.hex_af.Thm_BN_inner_self
-- name    : BN.inner_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:14.698372+00:00
-- url     : https://prove2.me/theorems/ddafbc6a-f504-59b3-8f10-c086f8049d63
-- title:
--   BN: inner self
-- statement:
--   The squared Frobenius norm is the sum of squares of entries.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L72-L74
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L72-L74

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
variable [Fintype n]

theorem BN.inner_self (B : Matrix n n ℝ) :
    inner B B = ∑ i, ∑ j, B i j ^ 2 := by sorry
