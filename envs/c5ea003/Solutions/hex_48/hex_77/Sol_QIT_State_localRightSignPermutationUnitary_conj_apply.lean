-- Prove2me | solution 1 for QIT.State.localRightSignPermutationUnitary_conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:55.360037+00:00
-- url     : https://prove2.me/submissions/dbf5a184-814f-4193-abc3-a20c6f19ccea

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement

















































































































































































































































































theorem diagonalSignUnitary_conj_apply
    {b : Type v} [Fintype b] [DecidableEq b]
    (ε : b → Bool) (X : CMatrix (Prod a b)) (i i' : a) (j j' : b) :
    (((localRightUnitary (a := a) (diagonalSignUnitary ε) : CMatrix (Prod a b)) *
        X * star (localRightUnitary (a := a) (diagonalSignUnitary ε) :
          CMatrix (Prod a b))) (i, j) (i', j')) =
      boolSignComplex (ε j) * X (i, j) (i', j') * boolSignComplex (ε j') := by
  simp only [localRightUnitary_coe, diagonalSignUnitary_coe, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal,
    Matrix.of_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ x : Prod a b,
      (∑ y : Prod a b,
        (((if i = y.1 then 1 else 0) *
            if j = y.2 then boolSignComplex (ε j) else 0) * X y x)) =
        boolSignComplex (ε j) * X (i, j) x := by
    intro x
    refine (Finset.sum_eq_single (i, j) ?_ ?_).trans ?_
    · intro y _ hy
      rcases y with ⟨y₁, y₂⟩
      by_cases hjy : j = y₂
      · by_cases hiy : i = y₁
        · exfalso
          apply hy
          exact Prod.ext hiy.symm hjy.symm
        · simp [hjy, hiy]
      · simp [hjy]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
    · simp
  simp_rw [hinner]
  refine (Finset.sum_eq_single (i', j') ?_ ?_).trans ?_
  · intro x _ hx
    rcases x with ⟨x₁, x₂⟩
    by_cases hjx : j' = x₂
    · by_cases hix : i' = x₁
      · exfalso
        apply hx
        exact Prod.ext hix.symm hjx.symm
      · have hix' : x₁ ≠ i' := fun h => hix h.symm
        simp [hjx, hix']
    · simp [hjx]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))
  · simp [mul_assoc]



















theorem permutationUnitary_conj_apply
    {b : Type v} [Fintype b] [DecidableEq b]
    (π : Equiv.Perm b) (X : CMatrix (Prod a b)) (i i' : a) (j j' : b) :
    (((localRightUnitary (a := a) (permutationUnitary π) : CMatrix (Prod a b)) *
        X * star (localRightUnitary (a := a) (permutationUnitary π) :
          CMatrix (Prod a b))) (i, j) (i', j')) =
      X (i, π j) (i', π j') := by
  simp only [localRightUnitary_coe, permutationUnitary_coe, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply]
  have hinner : ∀ x : Prod a b,
      (∑ y : Prod a b,
        (((if i = y.1 then 1 else 0) * if π j = y.2 then 1 else 0) * X y x)) =
        X (i, π j) x := by
    intro x
    refine (Finset.sum_eq_single (i, π j) ?_ ?_).trans ?_
    · intro y _ hy
      rcases y with ⟨y₁, y₂⟩
      by_cases hiy : i = y₁
      · by_cases hjy : π j = y₂
        · exfalso
          apply hy
          exact Prod.ext hiy.symm hjy.symm
        · simp [hiy, hjy]
      · simp [hiy]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
    · simp
  simp_rw [hinner]
  refine (Finset.sum_eq_single (i', π j') ?_ ?_).trans ?_
  · intro x _ hx
    rcases x with ⟨x₁, x₂⟩
    by_cases hix : i' = x₁
    · by_cases hjx : π j' = x₂
      · exfalso
        apply hx
        exact Prod.ext hix.symm hjx.symm
      · simp [hix, hjx]
    · have hix' : x₁ ≠ i' := fun h => hix h.symm
      simp [hix']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))
  · simp















/-- Local-right unitaries respect multiplication. -/
theorem localRightUnitary_mul {b : Type v} [Fintype b] [DecidableEq b]
    (U V : Matrix.unitaryGroup b ℂ) :
    (localRightUnitary (a := a) (U * V) : CMatrix (Prod a b)) =
      (localRightUnitary (a := a) U : CMatrix (Prod a b)) *
        (localRightUnitary (a := a) V : CMatrix (Prod a b)) := by
  rw [localRightUnitary_coe, localRightUnitary_coe, localRightUnitary_coe]
  change Matrix.kronecker (1 : CMatrix a) ((U * V : Matrix.unitaryGroup b ℂ) : CMatrix b) =
    Matrix.kronecker (1 : CMatrix a) (U : CMatrix b) *
      Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)
  simpa using
    (Matrix.mul_kronecker_mul (1 : CMatrix a) (1 : CMatrix a)
      (U : CMatrix b) (V : CMatrix b))





end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    (ε : b → Bool) (π : Equiv.Perm b) (X : CMatrix (Prod a b))
    (i i' : a) (j j' : b) :
    (((localRightUnitary (a := a) (permutationUnitary π * diagonalSignUnitary ε) :
          CMatrix (Prod a b)) *
        X *
        star (localRightUnitary (a := a) (permutationUnitary π * diagonalSignUnitary ε) :
          CMatrix (Prod a b))) (i, j) (i', j')) =
      boolSignComplex (ε (π j)) * X (i, π j) (i', π j') *
        boolSignComplex (ε (π j')) := by
  classical
  let P : CMatrix (Prod a b) := localRightUnitary (a := a) (permutationUnitary π)
  let D : CMatrix (Prod a b) := localRightUnitary (a := a) (diagonalSignUnitary ε)
  have hmul :
      (localRightUnitary (a := a) (permutationUnitary π * diagonalSignUnitary ε) :
          CMatrix (Prod a b)) = P * D := by
    simpa [P, D] using
      localRightUnitary_mul (a := a) (U := permutationUnitary π)
        (V := diagonalSignUnitary ε)
  calc
    (((localRightUnitary (a := a) (permutationUnitary π * diagonalSignUnitary ε) :
          CMatrix (Prod a b)) *
        X *
        star (localRightUnitary (a := a) (permutationUnitary π * diagonalSignUnitary ε) :
          CMatrix (Prod a b))) (i, j) (i', j')) =
        (P * (D * X * star D) * star P) (i, j) (i', j') := by
          rw [hmul, star_mul]
          simp [P, D, mul_assoc]
    _ = (D * X * star D) (i, π j) (i', π j') := by
          simpa [P] using
            permutationUnitary_conj_apply (a := a) π (D * X * star D) i i' j j'
    _ = boolSignComplex (ε (π j)) * X (i, π j) (i', π j') *
          boolSignComplex (ε (π j')) := by
          simpa [D] using
            diagonalSignUnitary_conj_apply (a := a) ε X i i' (π j) (π j')
