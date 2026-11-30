-- Prove2me | Theorems.hex_ea.hex_9a.Thm_ColomboGeneralK2_VandermondeKernel_naturalPowerMatrix_factorization
-- name    : ColomboGeneralK2.VandermondeKernel.naturalPowerMatrix_factorization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:00.280648+00:00
-- url     : https://prove2.me/theorems/ea9a12e9-fba1-584b-926f-116307bc9ca4
-- title:
--   Vandermonde Kernel: natural Power Matrix factorization
-- statement:
--   `X = A * [I, -Cᵀ]` in the natural low/high column order.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L533-L540
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L533-L540

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.naturalPowerMatrix_factorization (m : Nat) (x : Fin (2 * m) → K) :
    naturalPowerMatrix m x =
      vandermondeBlock m x *
        horizontalBlocks (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
          (-(kernelLowBlock m x)ᵀ) := by sorry
