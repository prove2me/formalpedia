-- Prove2me | Theorems.hex_e6.hex_eb.Thm_FourCubes_Minimum_scaled_inverse_of_rational_representation
-- name    : FourCubes.Minimum.scaled_inverse_of_rational_representation
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:47:04.418631+00:00
-- url     : https://prove2.me/theorems/e6eb0ede-506c-5f71-b5c7-dc0842242b9f
-- title:
--   Clear denominators in a polynomial inverse
-- statement:
--   In a characteristic-zero field K containing Q, suppose z times the evaluation of a rational polynomial rep at alpha equals 1. There exist an integer polynomial inv and a nonzero integer n with z times inv(alpha) equal to n.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPoleGenerator.lean#L52-L71

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FourCubes.Minimum

open Polynomial



/-- Clearing the rational coefficients of an inverse representation
produces a scaled inverse over the integers. -/
theorem scaled_inverse_of_rational_representation {K : Type*} [Field K] [CharZero K]
    [Algebra ℚ K] [IsScalarTower ℤ ℚ K]
    (alpha z : K) (rep : ℚ[X]) (hr : z * aeval alpha rep = 1) :
    ∃ (inv : ℤ[X]) (n : ℤ), n ≠ 0 ∧ z * aeval alpha inv = (n : K) := by sorry

end FourCubes.Minimum
