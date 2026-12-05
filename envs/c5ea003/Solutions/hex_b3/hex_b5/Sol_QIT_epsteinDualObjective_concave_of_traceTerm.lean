-- Prove2me | solution 1 for QIT.epsteinDualObjective_concave_of_traceTerm
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:41:25.117777+00:00
-- url     : https://prove2.me/submissions/157740ac-4f41-4449-9664-837c6248e8a5

import Definitions.hex_51.hex_83.Def_QIT_Information_Renyi_FrankLieb_Variational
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
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]






































omit [DecidableEq a] in
/-- The real trace of a binary complex-matrix convex combination is the same
binary convex combination of the real traces. -/
theorem cMatrixConvexCombination_trace_re
    (t : ℝ) (A B : CMatrix a) :
    ((cMatrixConvexCombination t A B).trace).re =
      t * A.trace.re + (1 - t) * B.trace.re := by
  simp [cMatrixConvexCombination, Matrix.trace_add, Matrix.trace_smul,
    Complex.mul_re]

























omit [DecidableEq a] in
/-- The linear penalty term in the Epstein--Young objective is affine in the
side variable. -/
theorem epsteinDualObjective_penalty_convexCombination
    (X₁ X₂ : CMatrix a) (c t : ℝ) :
    ((1 - c) / c) * (cMatrixConvexCombination t X₁ X₂).trace.re =
      t * (((1 - c) / c) * X₁.trace.re) +
        (1 - t) * (((1 - c) / c) * X₂.trace.re) := by
  rw [cMatrixConvexCombination_trace_re]
  ring















end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

theorem solution
    (K σ₁ σ₂ X₁ X₂ : CMatrix a)
    {c t : ℝ} (hc_pos : 0 < c)
    (htrace :
      t * ((((star K * CFC.rpow σ₁ c * K) *
              CFC.rpow X₁ (1 - c)).trace).re) +
          (1 - t) * ((((star K * CFC.rpow σ₂ c * K) *
              CFC.rpow X₂ (1 - c)).trace).re) ≤
        ((((star K * CFC.rpow (cMatrixConvexCombination t σ₁ σ₂) c * K) *
            CFC.rpow (cMatrixConvexCombination t X₁ X₂) (1 - c)).trace).re)) :
    t * epsteinDualObjective K σ₁ X₁ c +
        (1 - t) * epsteinDualObjective K σ₂ X₂ c ≤
      epsteinDualObjective K (cMatrixConvexCombination t σ₁ σ₂)
        (cMatrixConvexCombination t X₁ X₂) c := by
  let T₁ : ℝ :=
    ((((star K * CFC.rpow σ₁ c * K) *
      CFC.rpow X₁ (1 - c)).trace).re)
  let T₂ : ℝ :=
    ((((star K * CFC.rpow σ₂ c * K) *
      CFC.rpow X₂ (1 - c)).trace).re)
  let Tt : ℝ :=
    ((((star K * CFC.rpow (cMatrixConvexCombination t σ₁ σ₂) c * K) *
      CFC.rpow (cMatrixConvexCombination t X₁ X₂) (1 - c)).trace).re)
  have htrace' : t * T₁ + (1 - t) * T₂ ≤ Tt := by
    simpa [T₁, T₂, Tt] using htrace
  have hinv_nonneg : 0 ≤ 1 / c := div_nonneg zero_le_one hc_pos.le
  have hscaled :
      (1 / c) * (t * T₁ + (1 - t) * T₂) ≤ (1 / c) * Tt :=
    mul_le_mul_of_nonneg_left htrace' hinv_nonneg
  have hpenalty :
      ((1 - c) / c) * (cMatrixConvexCombination t X₁ X₂).trace.re =
        t * (((1 - c) / c) * X₁.trace.re) +
          (1 - t) * (((1 - c) / c) * X₂.trace.re) :=
    epsteinDualObjective_penalty_convexCombination X₁ X₂ c t
  unfold epsteinDualObjective
  dsimp [T₁, T₂, Tt] at hscaled
  rw [hpenalty]
  nlinarith
