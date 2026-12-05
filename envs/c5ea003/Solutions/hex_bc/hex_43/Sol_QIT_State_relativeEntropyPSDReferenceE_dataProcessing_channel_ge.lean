-- Prove2me | solution 1 for QIT.State.relativeEntropyPSDReferenceE_dataProcessing_channel_ge
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:31.366655+00:00
-- url     : https://prove2.me/submissions/68e8f458-4ab9-415f-95f9-10e2ce7d6f2c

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
import Theorems.hex_06.hex_50.Thm_QIT_State_sandwichedRenyiPSDReferenceE_dataProcessing_channel_of_half_le_lt_one_or_one_lt

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Sandwiched Renyi alpha-to-one data-processing bridge

Source-limit data processing obtained by taking the right-limit of the
PSD-reference sandwiched Renyi data-processing theorem.
-/



open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

open QIT

universe u v



open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (Phi : Channel a b) :
    relativeEntropyPSDReferenceE rho sigma hSigma >=
      relativeEntropyPSDReferenceE
        (Phi.applyState rho) (Phi.map sigma) (Phi.mapsPositive sigma hSigma) := by
  classical
  by_cases hSupport : Matrix.Supports rho.matrix sigma
  · have hOutSupport :
        Matrix.Supports (Phi.applyState rho).matrix (Phi.map sigma) :=
      channel_applyState_supports_of_supports rho hSigma Phi hSupport
    rw [relativeEntropyPSDReferenceE_eq_limsup_of_supports rho hSigma hSupport,
      relativeEntropyPSDReferenceE_eq_limsup_of_supports
        (Phi.applyState rho) (Phi.mapsPositive sigma hSigma) hOutSupport]
    exact
      Filter.limsup_le_limsup
        (Filter.Eventually.of_forall fun alpha =>
          sandwichedRenyiPSDReferenceE_dataProcessing_channel_of_half_le_lt_one_or_one_lt
            rho hSigma Phi alpha.1 (Or.inr alpha.2))
        (β := EReal)
  · rw [relativeEntropyPSDReferenceE_eq_top_of_not_supports rho hSigma hSupport]
    exact le_top
