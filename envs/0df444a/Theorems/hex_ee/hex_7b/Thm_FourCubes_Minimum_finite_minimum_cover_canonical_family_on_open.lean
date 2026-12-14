-- Prove2me | Theorems.hex_ee.hex_7b.Thm_FourCubes_Minimum_finite_minimum_cover_canonical_family_on_open
-- name    : FourCubes.Minimum.finite_minimum_cover_canonical_family_on_open
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:07:34.551689+00:00
-- url     : https://prove2.me/theorems/ee7bdb6c-ddd2-5e9f-aa44-0eb1ca35ec1b
-- title:
--   finite minimum cover canonical family on open
-- statement:
--   For a zero-cube-sum Eisenstein polynomial quadruple, there is a finite family of 22 rational polynomials recovering the two coordinates of the canonical test gcds at integral source inputs hitting a primitive test value up to sign on the open locus of nonzero first selected factors.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdNormalization.lean#L106-L159

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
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
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Theorems.hex_8b.hex_f6.Thm_FourCubes_Minimum_finite_minimum_cover_rational_gcd_family_on_open
import Theorems.hex_eb.hex_10.Thm_FourCubes_Minimum_minimum_test_gcd_scalar

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial



section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]





end FractionCoefficients







set_option maxHeartbeats 500000 in
/-- Normalize the finite family from §5.1 to the actual eleven test
table entries, and split each entry in the rational basis 1, ω. -/
theorem finite_minimum_cover_canonical_family_on_open {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumGcdNormalization_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → p2m_FourCubes_MinimumGcdNormalization_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval s))).1 ≠ 0) →
        (q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r,
          let z := minimumRationalEmbedding
            ((minimumTestCanonicalGcd (algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField) r).eval (algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField ∘ s))
          (P r false).eval (fun i => (t i : ℚ)) = z.re ∧
            (P r true).eval (fun i => (t i : ℚ)) = z.im := by sorry







end FourCubes.Minimum
