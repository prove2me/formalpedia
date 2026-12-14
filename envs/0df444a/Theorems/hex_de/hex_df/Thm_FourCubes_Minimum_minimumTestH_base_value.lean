-- Prove2me | Theorems.hex_de.hex_df.Thm_FourCubes_Minimum_minimumTestH_base_value
-- name    : FourCubes.Minimum.minimumTestH_base_value
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:33:21.496808+00:00
-- url     : https://prove2.me/theorems/dedf97c0-84a1-52b6-a29e-7f9dff5557a1
-- title:
--   An explicit base value of the polynomial test family
-- statement:
--   At the prescribed integral test-family input, the quadruple H evaluates to (3,−6,5,4).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumTestFamily.lean#L148-L162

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

set_option autoImplicit false

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial



































/-- The value at s₀ supplies the primitive residue and the four nonzero
sums used in the inert-prime argument. -/
theorem minimumTestH_base_value :
    minimumTestH.map (eval minimumTestBaseInput) = ⟨3,-6,5,4⟩ := by sorry



section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)























end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum
