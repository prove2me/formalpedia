-- Prove2me | solution 1 for QIT.State.abs_rpow_one_add_sub_self_div_le_neg_mul_log_of_Icc
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:32.910495+00:00
-- url     : https://prove2.me/submissions/47618b5c-6772-458c-93a4-d2219cbe40c9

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
    {x p : Real} (hp : 0 < p) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(x ^ (1 + p) - x) / p| ≤ -(x * Real.log x) := by
  rcases lt_or_eq_of_le hx0 with hxpos | rfl
  · have hpne : p ≠ 0 := ne_of_gt hp
    have hpow_add : x ^ (1 + p) = x * x ^ p := by
      rw [Real.rpow_add hxpos 1 p, Real.rpow_one]
    have hxp_le_one : x ^ p ≤ 1 := Real.rpow_le_one hx0 hx1 hp.le
    have hdiff_nonpos : x ^ (1 + p) - x ≤ 0 := by
      rw [hpow_add]
      have hmul : x * x ^ p ≤ x * 1 :=
        mul_le_mul_of_nonneg_left hxp_le_one hx0
      linarith
    have hquot_nonpos : (x ^ (1 + p) - x) / p ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hdiff_nonpos hp.le
    rw [abs_of_nonpos hquot_nonpos]
    have hlog_le : p * Real.log x ≤ x ^ p - 1 := by
      have h :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos p)
      simpa [Real.log_rpow hxpos p] using h
    have hmain : 1 - x ^ p ≤ -p * Real.log x := by
      linarith
    have hscaled :
        x * (1 - x ^ p) / p ≤ x * (-p * Real.log x) / p := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmain hx0) hp.le
    have hleft :
        -((x ^ (1 + p) - x) / p) = x * (1 - x ^ p) / p := by
      rw [hpow_add]
      field_simp [hpne]
      ring
    have hright :
        x * (-p * Real.log x) / p = -(x * Real.log x) := by
      field_simp [hpne]
    calc
      -((x ^ (1 + p) - x) / p)
          = x * (1 - x ^ p) / p := hleft
      _ ≤ x * (-p * Real.log x) / p := hscaled
      _ = -(x * Real.log x) := hright
  · have hp1 : (1 : Real) + p ≠ 0 := by linarith
    simp [Real.zero_rpow hp1]
