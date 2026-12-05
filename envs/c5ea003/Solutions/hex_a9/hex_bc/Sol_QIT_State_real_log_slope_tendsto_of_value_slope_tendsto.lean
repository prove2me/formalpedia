-- Prove2me | solution 1 for QIT.State.real_log_slope_tendsto_of_value_slope_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:24.027784+00:00
-- url     : https://prove2.me/submissions/31bbe4f8-d4a6-48b5-bdc0-e9e87cab2391

import Definitions.hex_de.hex_da.Def_QIT_Information_Renyi_RenyiDPI_TraceLogBridge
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/



open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

open QIT

universe u v





open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    {β : Type*} {l : Filter β} {T denom : β -> Real} {L : Real}
    (hT : Filter.Tendsto T l (nhds 1))
    (hslope : Filter.Tendsto (fun b => (T b - 1) / denom b) l (nhds L))
    (hdenom : ∀ᶠ b in l, denom b ≠ 0) :
    Filter.Tendsto (fun b => Real.log (T b) / denom b) l (nhds L) := by
  have hlogSlope :
      Filter.Tendsto (dslope Real.log 1) (nhds 1) (nhds (1 : Real)) := by
    have hcont : ContinuousAt (dslope Real.log 1) (1 : Real) :=
      continuousAt_dslope_same.2
        (Real.hasDerivAt_log one_ne_zero).differentiableAt
    simpa [dslope_same, Real.deriv_log] using hcont.tendsto
  have hprod :
      Filter.Tendsto
        (fun b => dslope Real.log 1 (T b) * ((T b - 1) / denom b))
        l (nhds (1 * L)) :=
    (hlogSlope.comp hT).mul hslope
  have hprod' :
      Filter.Tendsto
        (fun b => dslope Real.log 1 (T b) * ((T b - 1) / denom b))
        l (nhds L) := by
    simpa using hprod
  refine hprod'.congr' ?_
  filter_upwards [hdenom] with b hb
  by_cases hTb : T b = 1
  · simp [hTb, Real.log_one]
  · have hsub : T b - 1 ≠ 0 := sub_ne_zero.mpr hTb
    rw [dslope_of_ne Real.log hTb]
    simp [slope, Real.log_one, hb, div_eq_mul_inv, mul_comm, mul_assoc]
    calc
      (T b - 1) * ((T b - 1)⁻¹ * Real.log (T b))
          = ((T b - 1) * (T b - 1)⁻¹) * Real.log (T b) := by ring
      _ = Real.log (T b) := by rw [mul_inv_cancel₀ hsub, one_mul]
