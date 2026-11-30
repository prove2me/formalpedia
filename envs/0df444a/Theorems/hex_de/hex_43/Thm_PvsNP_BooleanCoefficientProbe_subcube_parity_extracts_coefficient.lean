-- Prove2me | Theorems.hex_de.hex_43.Thm_PvsNP_BooleanCoefficientProbe_subcube_parity_extracts_coefficient
-- name    : PvsNP.BooleanCoefficientProbe.subcube_parity_extracts_coefficient
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T17:07:01.336349+00:00
-- url     : https://prove2.me/theorems/de4395ef-f077-57e4-8e4c-af4d4a7fe9a1
-- title:
--   Boolean subcube parity extracts a multilinear coefficient
-- statement:
--   Let a multilinear Boolean polynomial over the field with two elements be specified by a finite set of monomials and a coefficient for each. Fix a set of variables S. Sum the polynomial values on the indicator assignments of every subset of S. The result is the coefficient of the monomial on S, and is zero if that monomial is absent.
-- source:
--   Boolean Möbius inversion used to read the high-degree signatures of restricted Boolean circuits.

import Mathlib
set_option autoImplicit false

theorem PvsNP.BooleanCoefficientProbe.subcube_parity_extracts_coefficient {Index : Type} [DecidableEq Index]
    (support : Finset (Finset Index)) (coeff : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ point ∈ probe.powerset, ∑ vars ∈ support,
      coeff vars * (if vars ⊆ point then 1 else 0)) =
      if probe ∈ support then coeff probe else 0 := by sorry
