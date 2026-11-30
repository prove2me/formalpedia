-- Prove2me | Theorems.hex_e4.hex_b7.Thm_NRR_FiniteGenericPerturbation_determinantPath_ne_zero_of_target
-- name    : NRR.FiniteGenericPerturbation.determinantPath_ne_zero_of_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:12.693351+00:00
-- url     : https://prove2.me/theorems/e4b7fcf7-7ce8-4dd5-8d6a-8f9de3ef98a4
-- title:
--   Finite Generic Perturbation: determinant Path ne zero of target
-- statement:
--   A regular target matrix gives a nonzero determinant polynomial.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L51-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L51-L58

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.determinantPath_ne_zero_of_target
    (A B : Matrix n n Real) (hB : Matrix.det B ≠ 0) :
    determinantPath A B ≠ 0 := by sorry
