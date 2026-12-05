-- Prove2me | Definitions.hex_de.hex_da.Def_QIT_Information_Renyi_RenyiDPI_TraceLogBridge
-- name    : QIT_Information_Renyi_RenyiDPI_TraceLogBridge
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:07:19.089372+00:00
-- url     : https://prove2.me/theorems/dedab41e-2fb8-5800-a9fd-dad3701e25de
-- title:
--   Sandwiched Renyi alpha-to-one trace-log bridge
-- statement:
--   High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
--   endpoint bridge declarations for sandwiched Renyi.
--
--   The right-neighborhood filter `alpha -> 1+` on orders satisfying `1 < alpha`. The high-`alpha` sandwiched Renyi curve used to define the source-limit relative entropy quantity. Source-limit extended-real PSD-reference relative entropy.  For supported inputs this is the `limsup` of the high-`alpha` sandwiched Renyi relative entropy along `alpha -> 1+`; unsupported inputs use the standard extended-real top branch.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/TraceLogBridge.lean

import Definitions.hex_0e.hex_48.Def_QIT_Information_Renyi_FrankLieb_DPI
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

namespace QIT

universe u v

noncomputable section

noncomputable local instance cMatrixCStarAlgebraForRelativeEntropyDPI
    {n : Type*} [Fintype n] [DecidableEq n] : CStarAlgebra (CMatrix n) := {}

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]



























































/-- The right-neighborhood filter `alpha -> 1+` on orders satisfying
`1 < alpha`. -/
def relativeEntropyHighAlphaRightToOne : Filter {alpha : Real // 1 < alpha} :=
  Filter.comap (fun alpha : {alpha : Real // 1 < alpha} => alpha.1)
    (nhdsWithin (1 : Real) (Set.Ioi 1))









/-- The high-`alpha` sandwiched Renyi curve used to define the source-limit
relative entropy quantity. -/
def sandwichedRenyiPSDReferenceHighAlphaCurve
    (rho : State a) (sigma : CMatrix a) (hSigma : sigma.PosSemidef) :
    {alpha : Real // 1 < alpha} -> EReal :=
  fun alpha => sandwichedRenyiPSDReferenceE rho sigma hSigma alpha.1

/-- Source-limit extended-real PSD-reference relative entropy.

For supported inputs this is the `limsup` of the high-`alpha` sandwiched Renyi
relative entropy along `alpha -> 1+`; unsupported inputs use the standard
extended-real top branch. -/
noncomputable def relativeEntropyPSDReferenceE
    (rho : State a) (sigma : CMatrix a) (hSigma : sigma.PosSemidef) : EReal := by
  classical
  exact
    if Matrix.Supports rho.matrix sigma then
      Filter.limsup
        (sandwichedRenyiPSDReferenceHighAlphaCurve rho sigma hSigma)
        relativeEntropyHighAlphaRightToOne
    else
      (⊤ : EReal)

@[simp]
theorem relativeEntropyPSDReferenceE_eq_top_of_not_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : ¬ Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceE rho sigma hSigma = (⊤ : EReal) := by
  simp [relativeEntropyPSDReferenceE, hSupport]

@[simp]
theorem relativeEntropyPSDReferenceE_eq_limsup_of_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceE rho sigma hSigma =
      Filter.limsup
        (sandwichedRenyiPSDReferenceHighAlphaCurve rho sigma hSigma)
        relativeEntropyHighAlphaRightToOne := by
  simp [relativeEntropyPSDReferenceE, hSupport]





























end State

end

end QIT


