-- Prove2me | Theorems.hex_e5.hex_74.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inl
-- name    : ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:24.834493+00:00
-- url     : https://prove2.me/theorems/e5745d54-683c-48c9-a69f-285e2a41f380
-- title:
--   Vandermonde Kernel: natural Column Equiv inl
-- statement:
--   The Vandermonde Kernel construction uses the natural Column Equiv inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L409-L412
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L409-L412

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

theorem ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inl (m : Nat) (j : Fin (2 * m)) :
    naturalColumnEquiv m (Sum.inl j) = lowColumn m j := by sorry
