-- Prove2me | solution 1 for QIT.andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef_prime
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:07.309218+00:00
-- url     : https://prove2.me/submissions/64d8e7da-0566-4d24-beca-a5c993e08b94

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
import Theorems.hex_9a.hex_43.Thm_QIT_andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef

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

theorem solution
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
          (t • B₁ + (1 - t) • B₂)) s μ) :
    t • (∫ r in s, (r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A₁ B₁ ∂μ) +
        (1 - t) • (∫ r in s, (r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A₂ B₂ ∂μ)
      ≤
    (∫ r in s, (r ^ (p - 1)) •
        Matrix.andoResolventIntegrand (a := a) (b := b) r
          (t • A₁ + (1 - t) • A₂)
          (t • B₁ + (1 - t) • B₂) ∂μ) := by
  let F₁ : ℝ → CMatrix (a × b) := fun r =>
    (r ^ (p - 1)) • Matrix.andoResolventIntegrand (a := a) (b := b) r A₁ B₁
  let F₂ : ℝ → CMatrix (a × b) := fun r =>
    (r ^ (p - 1)) • Matrix.andoResolventIntegrand (a := a) (b := b) r A₂ B₂
  let Ft : ℝ → CMatrix (a × b) := fun r =>
    (r ^ (p - 1)) • Matrix.andoResolventIntegrand (a := a) (b := b) r
      (t • A₁ + (1 - t) • A₂)
      (t • B₁ + (1 - t) • B₂)
  have hbase :
      (∫ r in s, (t • F₁ r + (1 - t) • F₂ r) ∂μ) ≤
        (∫ r in s, Ft r ∂μ) := by
    simpa [F₁, F₂, Ft] using
      andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef
        (a := a) (b := b) hs hA₁ hA₂ hB₁ hB₂ ht0 ht1 hr_pos hI₁ hI₂ hIt
  have hI₁' : Integrable F₁ (μ.restrict s) := by
    simpa [IntegrableOn, F₁] using hI₁
  have hI₂' : Integrable F₂ (μ.restrict s) := by
    simpa [IntegrableOn, F₂] using hI₂
  have hleftIntegral :
      ∫ r in s, (t • F₁ r + (1 - t) • F₂ r) ∂μ =
        t • (∫ r in s, F₁ r ∂μ) + (1 - t) • (∫ r in s, F₂ r ∂μ) := by
    have hadd :=
      integral_add (μ := μ.restrict s) (hI₁'.smul t) (hI₂'.smul (1 - t))
    have hsmul₁ :
        ∫ r in s, t • F₁ r ∂μ = t • (∫ r in s, F₁ r ∂μ) := by
      simpa using (integral_smul (μ := μ.restrict s) t F₁)
    have hsmul₂ :
        ∫ r in s, (1 - t) • F₂ r ∂μ = (1 - t) • (∫ r in s, F₂ r ∂μ) := by
      simpa using (integral_smul (μ := μ.restrict s) (1 - t) F₂)
    simpa [Pi.add_apply, hsmul₁, hsmul₂] using hadd
  rw [hleftIntegral] at hbase
  simpa [F₁, F₂, Ft] using hbase
