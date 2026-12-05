-- Prove2me | solution 1 for QIT.State.psdTracePower_one_add_sub_trace_div_eq_trace_cfc_rpow_sub_self_div
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:18.401105+00:00
-- url     : https://prove2.me/submissions/8896531c-1b5b-4a70-91c7-58dfd3e3b549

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
    {A : CMatrix a} (hA : A.PosSemidef) {p : Real} (hp : 0 < p) :
    (psdTracePower A hA (1 + p) - A.trace.re) / p =
      ((cfc (fun x : Real => (x ^ (1 + p) - x) / p) A).trace).re := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hpowCont :
      ContinuousOn (fun x : Real => x ^ (1 + p)) (spectrum Real A) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + p)).continuousOn
  have hsubCont :
      ContinuousOn (fun x : Real => x ^ (1 + p) - x) (spectrum Real A) :=
    hpowCont.sub continuousOn_id
  have hcfc :
      cfc (fun x : Real => (x ^ (1 + p) - x) / p) A =
        (p⁻¹ : Real) • (CFC.rpow A (1 + p) - A) := by
    have hfun :
        (fun x : Real => (x ^ (1 + p) - x) / p) =
          (fun x : Real => p⁻¹ • (x ^ (1 + p) - x)) := by
      funext x
      simp [div_eq_mul_inv, mul_comm]
    rw [hfun]
    rw [cfc_smul _ (hf := hsubCont)]
    rw [show cfc (fun x : Real => x ^ (1 + p) - x) A =
        cfc (fun x : Real => x ^ (1 + p)) A - cfc (fun x : Real => x) A from
      cfc_sub (fun x : Real => x ^ (1 + p)) (fun x : Real => x) A
        (hf := hpowCont) (hg := continuousOn_id)]
    rw [cfc_id' Real A (ha := Matrix.IsHermitian.isSelfAdjoint hA.isHermitian)]
    have hrpowReal :
        CFC.rpow A (1 + p) = cfc (fun x : Real => x ^ (1 + p)) A := by
      simpa [CFC.rpow_eq_pow] using
        (CFC.rpow_eq_cfc_real (a := A) (y := 1 + p)
          (ha := Matrix.nonneg_iff_posSemidef.mpr hA))
    rw [← hrpowReal]
  rw [psdTracePower_eq, hcfc, Matrix.trace_smul, Matrix.trace_sub]
  simp [div_eq_mul_inv, hpne, mul_comm]
