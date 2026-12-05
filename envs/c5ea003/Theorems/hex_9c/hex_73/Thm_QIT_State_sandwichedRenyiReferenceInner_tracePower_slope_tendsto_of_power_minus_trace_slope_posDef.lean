-- Prove2me | Theorems.hex_9c.hex_73.Thm_QIT_State_sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_power_minus_trace_slope_posDef
-- name    : QIT.State.sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_power_minus_trace_slope_posDef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:35:30.178404+00:00
-- url     : https://prove2.me/theorems/9c73f4de-851f-5b57-ad19-c728f3ea5b22
-- title:
--   Once the moving-matrix self power term has its `alpha -> 1+` slope, the
-- statement:
--   Once the moving-matrix self power term has its `alpha -> 1+` slope, the
--   raw sandwiched trace-power slope follows from the proved reference-trace
--   endpoint.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/TraceLogBridge.lean#L495-L541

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

theorem QIT.State.sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_power_minus_trace_slope_posDef
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef)
    (hPowerMinusTrace :
      Filter.Tendsto
        (fun p : Real =>
          (psdTracePower (sandwichedRenyiReferenceInner rho sigma (1 + p))
              (sandwichedRenyiReferenceInner_posSemidef
                rho hSigma.posSemidef (1 + p))
              (1 + p) -
            (sandwichedRenyiReferenceInner rho sigma (1 + p)).trace.re) / p)
        (nhdsWithin (0 : Real) (Set.Ioi 0))
        (nhds (-rho.vonNeumann * Real.log 2))) :
    Filter.Tendsto
      (fun p : Real =>
        (psdTracePower (sandwichedRenyiReferenceInner rho sigma (1 + p))
            (sandwichedRenyiReferenceInner_posSemidef
              rho hSigma.posSemidef (1 + p))
            (1 + p) - 1) / p)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds
        (-rho.vonNeumann * Real.log 2 -
          (rho.matrix * psdLog sigma hSigma).trace.re)) := by sorry
