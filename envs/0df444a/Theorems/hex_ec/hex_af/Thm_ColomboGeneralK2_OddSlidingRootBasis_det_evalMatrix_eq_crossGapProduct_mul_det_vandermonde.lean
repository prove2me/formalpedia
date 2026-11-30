-- Prove2me | Theorems.hex_ec.hex_af.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde
-- name    : ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:33:12.950981+00:00
-- url     : https://prove2.me/theorems/ecafa3c1-6bd1-5197-9bd2-7458c20d691b
-- title:
--   Odd Sliding Root Basis: det eval Matrix eq cross Gap Product mul det vandermonde
-- statement:
--   Arbitrary-order sliding-root determinant, with polynomials as rows and
--   evaluation points as columns.  Transposition contributes no sign because a
--   square determinant is invariant under transpose.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L194-L205
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L194-L205

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section

theorem ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde
    (q : ℕ) (A B : ℕ → R) (y : Fin q → R) :
    (evalMatrix q A B y).det =
      crossGapProduct q A B * (Matrix.vandermonde y).det := by sorry
