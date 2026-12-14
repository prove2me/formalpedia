-- Prove2me | Theorems.hex_dc.hex_da.Thm_FourCubes_Minimum_minimum_rational_pair_norms
-- name    : FourCubes.Minimum.minimum_rational_pair_norms
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:03:00.765495+00:00
-- url     : https://prove2.me/theorems/dcda9111-a6ea-5702-a80a-4ba213ec2392
-- title:
--   minimum rational pair norms
-- statement:
--   Let a rational polynomial quadruple have zero cube sum, no nonunit common divisor and nonzero total sum and all complementary pair sums. There are rational polynomials G_j,U_j,A_j,B_j and nonzero rational scalars k_j,c such that the left sums are G_j U_j, U_j=k_j(A_j²−A_jB_j+B_j²), and the product of G_j is c times the total sum.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumContent.lean#L100-L130

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Theorems.hex_31.hex_84.Thm_FourCubes_Minimum_pair_sum_gcd_product
import Theorems.hex_3b.hex_c7.Thm_FourCubes_Minimum_reduced_pair_sum_rational_norm

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial













/-- Pair sums of a rationally primitive cubic tuple give the three
reduced norm quotients and the product of their gcds. -/
theorem minimum_rational_pair_norms {σ : Type*} (v : Quadruple (MvPolynomial σ ℚ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ, p ∣ v.x → p ∣ v.y → p ∣ v.z → p ∣ v.w → IsUnit p)
    (hs : minimumTotalSum v ≠ 0)
    (hL : ∀ j, minimumLeftPairSum v j ≠ 0) (hR : ∀ j, minimumRightPairSum v j ≠ 0) :
    ∃ (G U A B : Fin 3 → MvPolynomial σ ℚ) (k : Fin 3 → ℚ) (c : ℚ),
      (∀ j, k j ≠ 0) ∧ c ≠ 0 ∧
      (∀ j, minimumLeftPairSum v j = G j*U j) ∧
      (∀ j, U j = C (k j)*((A j)^2-A j*B j+(B j)^2)) ∧
      ∏ j, G j = C c * minimumTotalSum v := by sorry

























end FourCubes.Minimum
