-- Prove2me | Theorems.hex_ed.hex_d5.Thm_FourCubes_Minimum_polynomial_pair_gcd_specializes
-- name    : FourCubes.Minimum.polynomial_pair_gcd_specializes
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:40:57.471864+00:00
-- url     : https://prove2.me/theorems/edd575df-e3a5-5d12-9896-dd3d1b447665
-- title:
--   Specialization of selected polynomial gcds up to a finite Eisenstein correction
-- statement:
--   For a quadruple of multivariate polynomials over the integral Eisenstein ring satisfying the cubic identity, specialize at an integral point where every common divisor of the four values divides 1. Select one Eisenstein linear factor from each of the two coordinate pairs, not both identically zero. Their numerical gcd equals the evaluated polynomial gcd times a member of the defined finite Eisenstein correction set.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L560-L619

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Theorems.hex_55.hex_dd.Thm_FourCubes_Eisenstein_integerRing_lambda_prime
import Theorems.hex_75.hex_9f.Thm_FourCubes_Eisenstein_isUnit_coefficients
import Theorems.hex_b7.hex_6b.Thm_FourCubes_Minimum_primitive_normalized_pair_correction

set_option autoImplicit false

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum























































































/-- Apply the finite specialization correction to a single polynomial
row of a four-cube solution map. Only a pair of identically zero selected
polynomials is excluded. -/
theorem polynomial_pair_gcd_specializes {σ : Type*}
    (X Y Z W : MvPolynomial σ Eisenstein.IntegerRing)
    (hidentity : X^3+Y^3+Z^3+W^3 = 0) (i j : Fin 3)
    (point : σ → Eisenstein.IntegerRing)
    (hprim : ∀ q : Eisenstein.IntegerRing,
      q ∣ X.eval point → q ∣ Y.eval point → q ∣ Z.eval point → q ∣ W.eval point → q ∣ 1)
    (hpair : X + MvPolynomial.C (pairRoot QuadraticAlgebra.omega i)*Y ≠ 0 ∨
      Z + MvPolynomial.C (pairRoot QuadraticAlgebra.omega j)*W ≠ 0) :
    ∃ correction ∈ integralEisensteinCorrections,
      integralPairGcd (X.eval point+pairRoot QuadraticAlgebra.omega i*Y.eval point)
        (Z.eval point+pairRoot QuadraticAlgebra.omega j*W.eval point) =
      correction * (polynomialPairGcd (X+MvPolynomial.C (pairRoot QuadraticAlgebra.omega i)*Y)
        (Z+MvPolynomial.C (pairRoot QuadraticAlgebra.omega j)*W)).eval point := by sorry








end FourCubes.Minimum
