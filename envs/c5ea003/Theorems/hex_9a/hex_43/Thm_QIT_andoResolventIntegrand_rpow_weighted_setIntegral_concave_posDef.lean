-- Prove2me | Theorems.hex_9a.hex_43.Thm_QIT_andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef
-- name    : QIT.andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:37:15.314666+00:00
-- url     : https://prove2.me/theorems/9a43dde6-a0ed-5f22-b1db-3a8f0344d18a
-- title:
--   Integrated Loewner concavity of the positive weighted Ando resolvent
-- statement:
--   Integrated Loewner concavity of the positive weighted Ando resolvent
--   integrand.
--
--   This is the matrix-order strengthening of
--   `andoResolventIntegrand_rpow_weighted_setIntegral_trace_concave_posDef`.
--   It is the bridge needed to apply arbitrary positive trace functionals, rather
--   than only the ordinary trace.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/ScalarOperator.lean#L703-L756

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
import Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
import Definitions.hex_51.hex_a6.Def_QIT_Util_CMatrixCLM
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

theorem QIT.andoResolventIntegrand_rpow_weighted_setIntegral_concave_posDef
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
          (t • B₁ + (1 - t) • B₂) ∂μ) := by sorry
