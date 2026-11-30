-- Prove2me | Theorems.hex_e2.hex_a6.Thm_BN_isHermitian_eq_sum_smul_vecMulVec
-- name    : BN.isHermitian_eq_sum_smul_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:38:07.253025+00:00
-- url     : https://prove2.me/theorems/e2a684f4-ad1a-5ad7-b43e-65f6f8006c10
-- title:
--   BN: is Hermitian eq sum smul vec Mul Vec
-- statement:
--   The unitary diagonalization of a real Hermitian matrix expands as a sum of
--   real rank-one terms.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L180-L188
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L180-L188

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

theorem BN.isHermitian_eq_sum_smul_vecMulVec [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = ∑ k, hA.eigenvalues k •
      vecMulVec ((hA.eigenvectorUnitary : Matrix n n ℝ).col k)
        ((hA.eigenvectorUnitary : Matrix n n ℝ).col k) := by sorry
