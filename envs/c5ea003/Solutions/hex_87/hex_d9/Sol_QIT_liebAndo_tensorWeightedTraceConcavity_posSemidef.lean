-- Prove2me | solution 1 for QIT.liebAndo_tensorWeightedTraceConcavity_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:09.308249+00:00
-- url     : https://prove2.me/submissions/1ca0c4dc-3b98-481b-87bb-2fcc58ae07af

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
import Theorems.hex_74.hex_ae.Thm_QIT_liebAndo_tensorConcavity_posSemidef

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Hermitian PSD trace-pairing duality

This module provides the real Hilbert-space layer on Hermitian complex matrices
used by the SDP/conic-duality route.  The public API represents continuous real
linear functionals on Hermitian matrices by trace pairing against a Hermitian
matrix, and upgrades positive functionals on the PSD cone to PSD
representatives.

The ambient bridge starts from an arbitrary continuous real functional on the
ambient `CMatrix n` space, restricts it to Hermitian matrices, and extracts a
positive-semidefinite Hermitian trace-pairing representative.
-/


open scoped ComplexOrder MatrixOrder
open Matrix Complex

namespace QIT

universe u

noncomputable section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-! ## Matrix-level PSD trace-pairing support -/







/-- Positive trace functionals preserve Loewner inequalities. -/
public theorem cMatrix_trace_mul_le_of_le_posSemidef_left
    {A B W : CMatrix n} (hW : W.PosSemidef) (hAB : A ≤ B) :
    ((W * A).trace).re ≤ ((W * B).trace).re := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnonneg : 0 ≤ ((W * (B - A)).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hW hdiff
  have htrace :
      ((W * (B - A)).trace).re =
        ((W * B).trace).re - ((W * A).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
  rw [htrace] at hnonneg
  linarith





/-! ## Hermitian matrices as a real Hilbert space -/



namespace HermitianMatrix































































end HermitianMatrix





namespace HermitianMatrix





end HermitianMatrix

export HermitianMatrix (inner_eq_tracePairing norm_sq_eq_tracePairing_self)





























end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

open QIT



open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]

public theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    {p : ℝ≥0} (hp : p ∈ Set.Ioo (0 : ℝ≥0) 1)
    {A₁ A₂ : CMatrix a} {B₁ B₂ : CMatrix b} {W : CMatrix (a × b)}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hW : W.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * ((W * Matrix.kronecker
          (CFC.rpow A₁ (p : ℝ)) (CFC.rpow B₁ (1 - (p : ℝ)))).trace).re +
        (1 - t) *
          ((W * Matrix.kronecker
            (CFC.rpow A₂ (p : ℝ)) (CFC.rpow B₂ (1 - (p : ℝ)))).trace).re
      ≤
    ((W * Matrix.kronecker
      (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
      (CFC.rpow (t • B₁ + (1 - t) • B₂) (1 - (p : ℝ)))).trace).re := by
  let M₁ : CMatrix (a × b) :=
    Matrix.kronecker (CFC.rpow A₁ (p : ℝ)) (CFC.rpow B₁ (1 - (p : ℝ)))
  let M₂ : CMatrix (a × b) :=
    Matrix.kronecker (CFC.rpow A₂ (p : ℝ)) (CFC.rpow B₂ (1 - (p : ℝ)))
  let Mt : CMatrix (a × b) :=
    Matrix.kronecker
      (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
      (CFC.rpow (t • B₁ + (1 - t) • B₂) (1 - (p : ℝ)))
  have hmat : t • M₁ + (1 - t) • M₂ ≤ Mt := by
    simpa [M₁, M₂, Mt] using
      liebAndo_tensorConcavity_posSemidef
        (a := a) (b := b) (p := p) hp
        (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)
        hA₁ hA₂ hB₁ hB₂ ht0 ht1
  have htrace :=
    cMatrix_trace_mul_le_of_le_posSemidef_left hW hmat
  have hleft :
      ((W * (t • M₁ + (1 - t) • M₂)).trace).re =
        t * ((W * M₁).trace).re + (1 - t) * ((W * M₂).trace).re := by
    rw [mul_add, Matrix.trace_add, Complex.add_re]
    simp [Matrix.trace_smul, Complex.mul_re]
  rw [hleft] at htrace
  simpa [M₁, M₂, Mt] using htrace
