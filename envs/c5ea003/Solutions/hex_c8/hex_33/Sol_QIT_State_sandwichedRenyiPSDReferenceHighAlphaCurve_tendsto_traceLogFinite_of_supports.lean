-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceHighAlphaCurve_tendsto_traceLogFinite_of_supports
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:45:58.177969+00:00
-- url     : https://prove2.me/submissions/6df9ebe1-2f14-4681-ad4d-2fe142a0233f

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
import Theorems.hex_77.hex_5e.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaFinite_supportCompress_eq
import Theorems.hex_b1.hex_8e.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaFinite_tendsto_posDef_traceLog
import Theorems.hex_e1.hex_e0.Thm_QIT_psdSupportIndex_nonempty_of_trace_one_supports
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix








































































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity













































































theorem psdSupportCompressedState_support_nonempty
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Nonempty (psdSupportIndex σ hσ) :=
  psdSupportIndex_nonempty_of_trace_one_supports
    ρ.pos hσ ρ.trace_eq_one hSupport


























namespace SchattenOrder



















end SchattenOrder











































































































































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement















/-! ### Source regularization surface for singular PSD references -/













































































































































































































theorem psdSupportCompressedState_support_nonempty
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Nonempty (psdSupportIndex σ hσ) :=
  _root_.QIT.psdSupportCompressedState_support_nonempty ρ hσ hSupport







































end State

end

end QIT

end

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
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma) :
    Filter.Tendsto
      (sandwichedRenyiPSDReferenceHighAlphaCurve rho sigma hSigma)
      relativeEntropyHighAlphaRightToOne
      (nhds (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport : EReal)) := by
  classical
  letI : Nonempty (psdSupportIndex sigma hSigma) :=
    QIT.State.psdSupportCompressedState_support_nonempty rho hSigma hSupport
  let rhoC : State (psdSupportIndex sigma hSigma) :=
    QIT.State.psdSupportCompressedState rho hSigma hSupport
  let sigmaC : CMatrix (psdSupportIndex sigma hSigma) :=
    psdSupportCompress sigma hSigma sigma
  have hSigmaC : sigmaC.PosDef := by
    simpa [sigmaC] using QIT.State.psdSupportCompressedState_reference_posDef hSigma
  have hFiniteC :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_tendsto_posDef_traceLog
      rhoC hSigmaC
  have hFiniteC' :
      Filter.Tendsto
        (fun alpha : {alpha : Real // 1 < alpha} =>
          sandwichedRenyiPSDReferenceHighAlphaFinite
            rhoC sigmaC hSigmaC.posSemidef alpha.1)
        relativeEntropyHighAlphaRightToOne
        (nhds (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport)) := by
    simpa [relativeEntropyPSDReferenceTraceLogFinite, rhoC, sigmaC, hSigmaC]
      using hFiniteC
  have hFinite :
      Filter.Tendsto
        (fun alpha : {alpha : Real // 1 < alpha} =>
          sandwichedRenyiPSDReferenceHighAlphaFinite rho sigma hSigma alpha.1)
        relativeEntropyHighAlphaRightToOne
        (nhds (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport)) := by
    refine hFiniteC'.congr' ?_
    filter_upwards with alpha
    exact
      (sandwichedRenyiPSDReferenceHighAlphaFinite_supportCompress_eq
        rho hSigma hSupport alpha.1 alpha.2).symm
  refine (EReal.tendsto_coe.mpr hFinite).congr' ?_
  filter_upwards with alpha
  unfold sandwichedRenyiPSDReferenceHighAlphaCurve
  rw [sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt rho hSigma alpha.2]
  rw [sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports rho hSigma alpha.1 hSupport]
