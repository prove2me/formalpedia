-- Prove2me | solution 1 for QIT.andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:37:24.884477+00:00
-- url     : https://prove2.me/submissions/563a53ce-cff7-4b38-87ad-98b75b2cc77c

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
import Theorems.hex_44.hex_29.Thm_Matrix_andoResolventIntegrand_weighted_concave_posDef
import Theorems.hex_6a.hex_6c.Thm_QIT_cMatrix_setIntegral_mono

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Two-by-two block matrix helpers

Small wrappers for the `Sum`-indexed `2 × 2` block decomposition used by the
positive/negative spectral split. Trace-norm and matrix-square-root
specializations live in `QIT.States.TraceNorm.BlockMatrix`.
-/


open scoped ComplexOrder MatrixOrder

namespace Matrix

universe u v

noncomputable section

variable {α : Type u} {β : Type v}



























































section AndoResolvent

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]











/-- Positive fractional-power weights preserve Ando's pointwise
resolvent-integrand concavity. -/
theorem andoResolventIntegrand_rpow_weighted_concave_posDef
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {p r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • ((r ^ (p - 1)) • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
        (1 - t) •
          ((r ^ (p - 1)) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
      (r ^ (p - 1)) • andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) :=
  andoResolventIntegrand_weighted_concave_posDef
    hA₁ hA₂ hB₁ hB₂ hr (Real.rpow_nonneg hr.le (p - 1)) ht0 ht1

end AndoResolvent



end

end Matrix

namespace QIT

universe u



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
    (∫ r in s,
      (t • ((r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
        (1 - t) • ((r ^ (p - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A₂ B₂)) ∂μ)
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
  have hLeftInt : IntegrableOn (fun r : ℝ => t • F₁ r + (1 - t) • F₂ r) s μ :=
    (hI₁.smul t).add (hI₂.smul (1 - t))
  have hmono :
      ∀ r ∈ s, t • F₁ r + (1 - t) • F₂ r ≤ Ft r := by
    intro r hrs
    simpa [F₁, F₂, Ft] using
      Matrix.andoResolventIntegrand_rpow_weighted_concave_posDef
        hA₁ hA₂ hB₁ hB₂ (hr_pos r hrs) ht0 ht1 (p := p)
  simpa [F₁, F₂, Ft] using
    cMatrix_setIntegral_mono (a := a × b) hs hLeftInt hIt hmono
