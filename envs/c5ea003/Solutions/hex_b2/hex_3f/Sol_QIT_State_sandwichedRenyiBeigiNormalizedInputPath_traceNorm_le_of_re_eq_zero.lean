-- Prove2me | solution 1 for QIT.State.sandwichedRenyiBeigiNormalizedInputPath_traceNorm_le_of_re_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:02.530068+00:00
-- url     : https://prove2.me/submissions/3637212a-5445-4e78-bb30-54d08f21a04c

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_40.hex_36.Thm_QIT_MatrixMap_traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re
import Theorems.hex_43.hex_a6.Thm_QIT_MatrixMap_traceNorm_complex_smul_le
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    {A : CMatrix a} (hA : A.PosDef) {α C : ℝ} (hα : 0 < α)
    (hC : C = psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = 0) :
    traceNorm (sandwichedRenyiBeigiNormalizedInputPath A hA α C z) ≤ C := by
  let e : ℂ := (2 * (α : ℂ)) * z + (α : ℂ)
  let scalar : ℂ := Complex.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ))
  let Q : ℝ := psdTracePower A hA.posSemidef α
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have he_re : e.re = α := by
    simp [e, hz]
  have hscalar_norm : ‖scalar‖ = C ^ (1 - α) := by
    have hre :
        (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re =
          (1 - α) * Real.log C := by
      simp [Complex.mul_re, he_re]
    calc
      ‖scalar‖ = Real.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re := by
          simp [scalar, Complex.norm_exp]
      _ = Real.exp ((1 - α) * Real.log C) := by rw [hre]
      _ = C ^ (1 - α) := by
          rw [Real.rpow_def_of_pos hCpos]
          congr 1
          ring
  have hpower_trace :
      traceNorm (cMatrixPosDefComplexPower A hA e) = Q := by
    simpa [Q, he_re] using
      MatrixMap.traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re hA e
  have hQ_nonneg : 0 ≤ Q := by
    simpa [Q] using psdTracePower_nonneg A hA.posSemidef α
  have hC_def : C = Q ^ (1 / α) := by
    simpa [Q, psdSchattenPNorm, Internal.psdSchattenExpression] using hC
  have hQ_eq_Cpow : Q = C ^ α := by
    calc
      Q = Q ^ ((1 / α) * α) := by
          have hmul : (1 / α) * α = (1 : ℝ) := by field_simp [hα_ne]
          rw [hmul, Real.rpow_one]
      _ = (Q ^ (1 / α)) ^ α := by rw [Real.rpow_mul hQ_nonneg]
      _ = C ^ α := by rw [← hC_def]
  have hscale :=
    MatrixMap.traceNorm_complex_smul_le scalar
      (cMatrixPosDefComplexPower A hA e)
  calc
    traceNorm (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)
        ≤ ‖scalar‖ * traceNorm (cMatrixPosDefComplexPower A hA e) := by
          simpa [sandwichedRenyiBeigiNormalizedInputPath, scalar, e] using hscale
    _ = C ^ (1 - α) * Q := by rw [hscalar_norm, hpower_trace]
    _ = C ^ (1 - α) * C ^ α := by rw [hQ_eq_Cpow]
    _ = C ^ ((1 - α) + α) := by rw [← Real.rpow_add hCpos]
    _ = C := by
          ring_nf
          rw [Real.rpow_one]
