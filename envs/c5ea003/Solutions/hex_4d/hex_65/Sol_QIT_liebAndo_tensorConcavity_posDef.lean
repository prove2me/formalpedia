-- Prove2me | solution 1 for QIT.liebAndo_tensorConcavity_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:44:47.503295+00:00
-- url     : https://prove2.me/submissions/f607f09a-2972-4c84-a8c4-f2c49c8ad9f0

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
import Theorems.hex_61.hex_fd.Thm_Matrix_PosDef_convexCombination
import Theorems.hex_7e.hex_36.Thm_QIT_andoIntegralRepresentation_posDef
import Theorems.hex_06.hex_d9.Thm_QIT_andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef_prime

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

namespace QIT

noncomputable section

open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]

















































/-- Handoff from the Ando integral representation to the Lieb--Ando tensor
Loewner-concavity statement.

This matrix-order version is stronger than the trace form and is the right
input for Epstein/Frank--Lieb positive trace functionals. -/
theorem liebAndo_tensorConcavity_of_andoIntegralRepresentation_posDef
    {b : Type v} [Fintype b] [DecidableEq b]
    {μ : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    {A₁ A₂ : CMatrix a} {B₁ B₂ : CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr_pos : ∀ r ∈ s, 0 < r)
    (hI₁ : IntegrableOn
      (fun r : ℝ => (r ^ (p - 1)) •
        Matrix.andoResolventIntegrand (a := a) (b := b) r A₁ B₁) s μ)
    (hI₂ : IntegrableOn
      (fun r : ℝ => (r ^ (p - 1)) •
        Matrix.andoResolventIntegrand (a := a) (b := b) r A₂ B₂) s μ)
    (hIt : IntegrableOn
      (fun r : ℝ => (r ^ (p - 1)) •
        Matrix.andoResolventIntegrand (a := a) (b := b) r
          (t • A₁ + (1 - t) • A₂)
          (t • B₁ + (1 - t) • B₂)) s μ)
    (hRep₁ :
      Matrix.kronecker (CFC.rpow A₁ p) (CFC.rpow B₁ (1 - p)) =
        ∫ r in s, (r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A₁ B₁ ∂μ)
    (hRep₂ :
      Matrix.kronecker (CFC.rpow A₂ p) (CFC.rpow B₂ (1 - p)) =
        ∫ r in s, (r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A₂ B₂ ∂μ)
    (hRept :
      Matrix.kronecker
          (CFC.rpow (t • A₁ + (1 - t) • A₂) p)
          (CFC.rpow (t • B₁ + (1 - t) • B₂) (1 - p)) =
        ∫ r in s, (r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r
            (t • A₁ + (1 - t) • A₂)
            (t • B₁ + (1 - t) • B₂) ∂μ) :
    t • Matrix.kronecker (CFC.rpow A₁ p) (CFC.rpow B₁ (1 - p)) +
        (1 - t) •
          Matrix.kronecker (CFC.rpow A₂ p) (CFC.rpow B₂ (1 - p))
      ≤
    Matrix.kronecker
      (CFC.rpow (t • A₁ + (1 - t) • A₂) p)
      (CFC.rpow (t • B₁ + (1 - t) • B₂) (1 - p)) := by
  have hconc :=
    QIT.andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef_prime
      (a := a) (b := b) hs hA₁ hA₂ hB₁ hB₂ ht0 ht1 hr_pos hI₁ hI₂ hIt
  rw [hRep₁, hRep₂, hRept]
  exact hconc



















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
    {A₁ A₂ : CMatrix a} {B₁ B₂ : CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • Matrix.kronecker
          (CFC.rpow A₁ (p : ℝ)) (CFC.rpow B₁ (1 - (p : ℝ))) +
        (1 - t) •
          Matrix.kronecker
            (CFC.rpow A₂ (p : ℝ)) (CFC.rpow B₂ (1 - (p : ℝ)))
      ≤
    Matrix.kronecker
      (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
      (CFC.rpow (t • B₁ + (1 - t) • B₂) (1 - (p : ℝ))) := by
  obtain ⟨μ, hint, hrep⟩ := andoIntegralRepresentation_posDef (a := a) (b := b) hp
  have hAbar : (t • A₁ + (1 - t) • A₂).PosSemidef :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hA₁ ht0)
      (Matrix.PosSemidef.smul hA₂ (sub_nonneg.mpr ht1))
  have hBbar : (t • B₁ + (1 - t) • B₂).PosDef :=
    Matrix.PosDef.convexCombination hB₁ hB₂ ht0 ht1
  exact
    liebAndo_tensorConcavity_of_andoIntegralRepresentation_posDef
      (a := a) (b := b) (μ := μ) (s := Set.Ioi 0) measurableSet_Ioi
      hA₁ hA₂ hB₁ hB₂ ht0 ht1
      (by intro r hr; exact hr)
      (hint hA₁ hB₁)
      (hint hA₂ hB₂)
      (hint hAbar hBbar)
      (hrep hA₁ hB₁)
      (hrep hA₂ hB₂)
      (hrep hAbar hBbar)
