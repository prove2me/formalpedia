-- Prove2me | solution 1 for Nonadditivity.FourierRecord.marginals_from_expansion
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:58.925675+00:00
-- url     : https://prove2.me/submissions/f11eb76c-5146-4c63-ab1f-8e69b51a77f8

import Definitions.hex_3f.hex_1c.Def_CapacityGap_FourierRecord
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
















































end Nonadditivity.Affinity

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Matrix utilities

Matrix helper definitions for finite-dimensional QIT. The partial trace names
follow the source notation `Tr_A` and `Tr_B`: `partialTraceA` traces out the
`A` system and leaves the `B` system, while `partialTraceB` traces out `B` and
leaves `A` [Wilde2011Qst, qit-notes.tex:7690-7706].

The partial transpose names follow the same subsystem convention on product
indices: `partialTransposeA` transposes only the `A` indices and
`partialTransposeB` transposes only the `B` indices, matching the product-basis
PPT convention [Horodecki2007Entanglement, ent-review-last.tex:2234-2290].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section





variable {a : Type u} {b : Type v}



















/-- `Tr_B` commutes with scalar multiplication. -/
theorem partialTraceB_smul [Fintype b] (c : ℂ) (X : CMatrix (Prod a b)) :
    partialTraceB (c • X) = c • partialTraceB X := by
  ext i i'
  simp only [partialTraceB, Matrix.smul_apply, smul_eq_mul]
  exact (Finset.mul_sum _ _ _).symm



























































/-- Taking `Tr_B` of a Kronecker product leaves the first factor scaled by the
trace of the second factor [Wilde2011Qst, qit-notes.tex:7754-7762]. -/
theorem partialTraceB_kronecker [Fintype b] (M : CMatrix a) (N : CMatrix b) :
    partialTraceB (a := a) (b := b) (Matrix.kronecker M N) = matrixScale N.trace M := by
  ext i i'
  change (Finset.univ.sum fun j : b => M i i' * N j j) =
    (Finset.univ.sum fun j : b => N j j) * M i i'
  calc
    (Finset.univ.sum fun j : b => M i i' * N j j) =
        M i i' * (Finset.univ.sum fun j : b => N j j) := by
      simpa using (Finset.mul_sum Finset.univ (fun j : b => N j j) (M i i')).symm
    _ = (Finset.univ.sum fun j : b => N j j) * M i i' := by
      rw [mul_comm]











end

end QIT



/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/
noncomputable section
namespace Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]





















private theorem trB_sum {R A I : Type*} [Fintype R] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceB (∑ i, S i) = ∑ i, QIT.partialTraceB (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceB, Matrix.sum_apply]
  rw [Finset.sum_comm]














open scoped Kronecker







variable {I : Type*} [Fintype I] [Nonempty I]



































end Nonadditivity.FourierRecord

end

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/

open Nonadditivity
open Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]




































open scoped Kronecker

omit [Nonempty M] in

theorem solution {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → Matrix M M ℂ) (D : W → Matrix R R ℂ) (b : DensityMatrix (M × R))
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) =
      ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b) :
    (∑ w, C w*(C w)ᴴ) = QIT.partialTraceB b.matrix ∧
      (∑ w, (C w)ᴴ*C w) = QIT.partialTraceB b.matrix := by
  let S := ∑ w, C w ⊗ₖ D w
  let N : ℂ := Fintype.card R
  have hn : N ≠ 0 := by dsimp [N]; exact_mod_cast Fintype.card_ne_zero (α:=R)
  have rt : (Affinity.root b)ᴴ = Affinity.root b := (Affinity.root_psd b).isHermitian.eq
  have hr : ((Real.sqrt (Fintype.card R) : ℝ):ℂ)*((Real.sqrt (Fintype.card R) : ℝ):ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rfl
  have h₁ : S*Sᴴ = N • b.matrix := by
    dsimp [S]; rw [hexp, Matrix.conjTranspose_smul, rt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Affinity.root_sq, Complex.star_def, Complex.conj_ofReal, hr]
  have h₂ : Sᴴ*S = N • b.matrix := by
    dsimp [S]; rw [hexp, Matrix.conjTranspose_smul, rt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Affinity.root_sq, Complex.star_def, Complex.conj_ofReal, hr]
  have right (v w : W) : (D v*(D w)ᴴ).trace = if w=v then N else 0 := by
    rw [Matrix.trace_mul_comm, hD]
  have hk (X : CMatrix M) (Y : CMatrix R) :
      QIT.partialTraceB (Matrix.kroneckerMap (fun x y : ℂ => x*y) X Y) = Y.trace • X :=
    QIT.partialTraceB_kronecker X Y
  constructor
  · have hh := congrArg QIT.partialTraceB h₁
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, trB_sum, hk,
      right, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      QIT.partialTraceB_smul, ← Finset.smul_sum] at hh
    exact (smul_right_injective _ hn) hh
  · have hh := congrArg QIT.partialTraceB h₂
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, trB_sum, hk,
      hD, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      QIT.partialTraceB_smul, ← Finset.smul_sum] at hh
    exact (smul_right_injective _ hn) hh
