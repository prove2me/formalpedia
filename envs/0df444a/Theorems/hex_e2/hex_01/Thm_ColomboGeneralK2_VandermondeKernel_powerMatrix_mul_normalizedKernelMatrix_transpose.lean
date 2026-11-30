-- Prove2me | Theorems.hex_e2.hex_01.Thm_ColomboGeneralK2_VandermondeKernel_powerMatrix_mul_normalizedKernelMatrix_transpose
-- name    : ColomboGeneralK2.VandermondeKernel.powerMatrix_mul_normalizedKernelMatrix_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:54.012261+00:00
-- url     : https://prove2.me/theorems/e201cf1d-d8d9-52cd-b856-99cff0ea3fdb
-- title:
--   Vandermonde Kernel: power Matrix mul normalized Kernel Matrix transpose
-- statement:
--   The normalized rows still lie in the kernel of the power matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L179-L184
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L179-L184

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

theorem ColomboGeneralK2.VandermondeKernel.powerMatrix_mul_normalizedKernelMatrix_transpose (m : Nat)
    (x : Fin (2 * m) → K) :
    powerMatrix m x * (normalizedKernelMatrix m x)ᵀ = 0 := by sorry
