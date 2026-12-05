-- Prove2me | solution 1 for QIT.State.localRightSignPermutationTwirl_eq_marginalA_kronecker_maximallyMixed
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:44.479376+00:00
-- url     : https://prove2.me/submissions/c643d396-5d2b-4692-9259-a155b3254d74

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
import Theorems.hex_48.hex_77.Thm_QIT_State_localRightSignPermutationUnitary_conj_apply
import Theorems.hex_4f.hex_af.Thm_QIT_State_perm_orbit_sum_eq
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

























































































































































































































































































theorem boolSignComplex_sum_mul_eq_zero_of_ne
    {b : Type v} [Fintype b] [DecidableEq b] {j j' : b} (hjj' : j ≠ j') :
    (∑ ε : b → Bool, boolSignComplex (ε j) * boolSignComplex (ε j')) = 0 := by
  classical
  let S : ℂ := ∑ ε : b → Bool, boolSignComplex (ε j) * boolSignComplex (ε j')
  have hsum :
      S = -S := by
    calc
      S = ∑ ε : b → Bool,
          boolSignComplex ((flipBoolCoordinate j) ε j) *
            boolSignComplex ((flipBoolCoordinate j) ε j') := by
        dsimp [S]
        exact (Equiv.sum_comp (flipBoolCoordinate j)
          (fun ε : b → Bool => boolSignComplex (ε j) * boolSignComplex (ε j'))).symm
      _ = ∑ ε : b → Bool,
          -(boolSignComplex (ε j) * boolSignComplex (ε j')) := by
        refine Finset.sum_congr rfl ?_
        intro ε _
        have hj' : j' ≠ j := fun h => hjj' h.symm
        simp [hj']
      _ = -S := by
        simp [S, Finset.sum_neg_distrib]
  have htwo : (2 : ℂ) * S = 0 := by
    have hSS : S + S = 0 := by
      exact add_eq_zero_iff_eq_neg.mpr hsum
    calc
      (2 : ℂ) * S = S + S := by ring
      _ = 0 := hSS
  have htwo_ne : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_eq_zero.mp htwo |>.resolve_left htwo_ne















theorem perm_orbit_sum_card_mul {b : Type v} [Fintype b] [DecidableEq b]
    (f : b → ℂ) (j : b) :
    (Fintype.card b : ℂ) * (∑ π : Equiv.Perm b, f (π j)) =
      (Fintype.card (Equiv.Perm b) : ℂ) * ∑ k : b, f k := by
  classical
  have hconst : ∀ k : b,
      (∑ π : Equiv.Perm b, f (π k)) =
        ∑ π : Equiv.Perm b, f (π j) := by
    intro k
    exact perm_orbit_sum_eq f k j
  calc
    (Fintype.card b : ℂ) * (∑ π : Equiv.Perm b, f (π j)) =
        ∑ k : b, (∑ π : Equiv.Perm b, f (π j)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k : b, ∑ π : Equiv.Perm b, f (π k) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hconst k]
    _ = ∑ π : Equiv.Perm b, ∑ k : b, f (π k) := by
      rw [Finset.sum_comm]
    _ = ∑ π : Equiv.Perm b, ∑ k : b, f k := by
      refine Finset.sum_congr rfl ?_
      intro π _
      exact (Equiv.sum_comp π f)
    _ = (Fintype.card (Equiv.Perm b) : ℂ) * ∑ k : b, f k := by
      simp [Finset.sum_const, nsmul_eq_mul]

theorem perm_orbit_average_eq_uniform {b : Type v} [Fintype b] [DecidableEq b]
    (f : b → ℂ) (j : b) :
    (Fintype.card (Equiv.Perm b) : ℂ)⁻¹ *
        (∑ π : Equiv.Perm b, f (π j)) =
      (Fintype.card b : ℂ)⁻¹ * ∑ k : b, f k := by
  classical
  haveI : Nonempty b := ⟨j⟩
  let cB : ℂ := Fintype.card b
  let cP : ℂ := Fintype.card (Equiv.Perm b)
  let A : ℂ := ∑ π : Equiv.Perm b, f (π j)
  let S : ℂ := ∑ k : b, f k
  have hB : cB ≠ 0 := by
    dsimp [cB]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card b ≠ 0)
  have hP : cP ≠ 0 := by
    dsimp [cP]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm b) ≠ 0)
  have hmain : cB * A = cP * S := by
    dsimp [cB, cP, A, S]
    exact perm_orbit_sum_card_mul f j
  have hA : A = cB⁻¹ * (cP * S) := by
    calc
      A = (cB⁻¹ * cB) * A := by rw [inv_mul_cancel₀ hB, one_mul]
      _ = cB⁻¹ * (cB * A) := by rw [mul_assoc]
      _ = cB⁻¹ * (cP * S) := by rw [hmain]
  calc
    cP⁻¹ * A = cP⁻¹ * (cB⁻¹ * (cP * S)) := by rw [hA]
    _ = cB⁻¹ * S := by
      field_simp [hP]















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
    {b : Type v} [Fintype b] [DecidableEq b] [Nonempty b]
    (X : CMatrix (Prod a b)) :
    (∑ idx : (b → Bool) × Equiv.Perm b,
      ((Fintype.card ((b → Bool) × Equiv.Perm b) : ℂ)⁻¹) •
        ((localRightUnitary (a := a)
            (permutationUnitary idx.2 * diagonalSignUnitary idx.1) :
              CMatrix (Prod a b)) *
          X *
          star (localRightUnitary (a := a)
            (permutationUnitary idx.2 * diagonalSignUnitary idx.1) :
              CMatrix (Prod a b)))) =
      Matrix.kronecker (partialTraceB X) (maximallyMixed b).matrix := by
  classical
  ext x y
  rcases x with ⟨i, j⟩
  rcases y with ⟨i', j'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [localRightSignPermutationUnitary_conj_apply]
  simp only [smul_eq_mul]
  rw [← Finset.mul_sum]
  have hS : (Fintype.card (b → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (b → Bool) ≠ 0)
  have hP : (Fintype.card (Equiv.Perm b) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm b) ≠ 0)
  have hcard :
      ((Fintype.card ((b → Bool) × Equiv.Perm b) : ℂ)⁻¹) =
        (Fintype.card (b → Bool) : ℂ)⁻¹ *
          (Fintype.card (Equiv.Perm b) : ℂ)⁻¹ := by
    rw [Fintype.card_prod]
    rw [Nat.cast_mul]
    field_simp [hS, hP]
  have hcastB :
      ((((Fintype.card b : ℝ)⁻¹ : ℝ) : ℂ)) =
        (Fintype.card b : ℂ)⁻¹ := by
    have hcardR : (Fintype.card b : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card b ≠ 0)
    norm_num [hcardR]
  by_cases hjj' : j = j'
  · subst j'
    have hsum :
        (∑ idx : (b → Bool) × Equiv.Perm b,
          boolSignComplex (idx.1 (idx.2 j)) *
              X (i, idx.2 j) (i', idx.2 j) *
            boolSignComplex (idx.1 (idx.2 j))) =
          (Fintype.card (b → Bool) : ℂ) *
            ∑ π : Equiv.Perm b, X (i, π j) (i', π j) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.mul_sum, mul_left_comm, mul_comm]
    rw [hsum, hcard]
    calc
      ((Fintype.card (b → Bool) : ℂ)⁻¹ *
          (Fintype.card (Equiv.Perm b) : ℂ)⁻¹) *
          ((Fintype.card (b → Bool) : ℂ) *
            ∑ π : Equiv.Perm b, X (i, π j) (i', π j)) =
          (Fintype.card (Equiv.Perm b) : ℂ)⁻¹ *
            ∑ π : Equiv.Perm b, X (i, π j) (i', π j) := by
        field_simp [hS, hP]
      _ = (Fintype.card b : ℂ)⁻¹ * ∑ k : b, X (i, k) (i', k) := by
        exact perm_orbit_average_eq_uniform (fun k : b => X (i, k) (i', k)) j
      _ = (Matrix.kronecker (partialTraceB X) (maximallyMixed b).matrix)
          (i, j) (i', j) := by
        simp [partialTraceB, maximallyMixed_matrix, Matrix.kronecker,
          Matrix.kroneckerMap_apply, hcastB, mul_comm]
  · have hsum :
        (∑ idx : (b → Bool) × Equiv.Perm b,
          boolSignComplex (idx.1 (idx.2 j)) *
              X (i, idx.2 j) (i', idx.2 j') *
            boolSignComplex (idx.1 (idx.2 j'))) = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero ?_
      intro π _
      have hne : π j ≠ π j' := fun h => hjj' (π.injective h)
      calc
        (∑ ε : b → Bool,
          boolSignComplex (ε (π j)) *
              X (i, π j) (i', π j') *
            boolSignComplex (ε (π j'))) =
            X (i, π j) (i', π j') *
              (∑ ε : b → Bool,
                boolSignComplex (ε (π j)) * boolSignComplex (ε (π j'))) := by
          simp [Finset.mul_sum, mul_assoc, mul_comm]
        _ = 0 := by
          rw [boolSignComplex_sum_mul_eq_zero_of_ne hne, mul_zero]
    rw [hsum, mul_zero]
    simp [partialTraceB, maximallyMixed_matrix, Matrix.kronecker, Matrix.kroneckerMap_apply,
      hjj']
