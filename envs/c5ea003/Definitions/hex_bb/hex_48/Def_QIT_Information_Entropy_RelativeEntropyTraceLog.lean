-- Prove2me | Definitions.hex_bb.hex_48.Def_QIT_Information_Entropy_RelativeEntropyTraceLog
-- name    : QIT_Information_Entropy_RelativeEntropyTraceLog
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:04:17.697206+00:00
-- url     : https://prove2.me/theorems/bb4832b1-0407-5eb8-b0cc-a5352159d45d
-- title:
--   Trace-log quantum relative entropy
-- statement:
--   Low-level definitions for the ordinary/Umegaki relative entropy with the
--   support convention: the trace-log branch is used on supported inputs, and
--   `+infty` otherwise.
--
--   This module intentionally contains only the definitions and immediate branch
--   facts.  The right-limit bridge from sandwiched Renyi and the data-processing
--   proofs live in `QIT.Information.Entropy.RelativeEntropyDPI`.
--
--   Finite trace-log branch of PSD-reference quantum relative entropy.  The branch is written on the positive spectral support of the PSD reference. The compressed reference is positive definite there, so `psdLog` is the usual functional-calculus logarithm on the source-supported domain. Source-facing extended-real trace-log PSD-reference relative entropy.  This is the Khatri--Wilde/Tomamichel support convention: the trace-log finite branch is used when `rho` is supported by `sigma`; otherwise the value is `+infty`. Canonical state-state quantum relative entropy as an extended real, using the trace-log support convention.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/RelativeEntropyTraceLog.lean

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Trace-log quantum relative entropy

Low-level definitions for the ordinary/Umegaki relative entropy with the
support convention: the trace-log branch is used on supported inputs, and
`+infty` otherwise.

This module intentionally contains only the definitions and immediate branch
facts.  The right-limit bridge from sandwiched Renyi and the data-processing
proofs live in `QIT.Information.Entropy.RelativeEntropyDPI`.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u

noncomputable section



namespace Matrix





end Matrix

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]









/-- Finite trace-log branch of PSD-reference quantum relative entropy.

The branch is written on the positive spectral support of the PSD reference.
The compressed reference is positive definite there, so `psdLog` is the usual
functional-calculus logarithm on the source-supported domain. -/
noncomputable def relativeEntropyPSDReferenceTraceLogFinite
    (rho : State a) (sigma : CMatrix a) (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma) : Real := by
  classical
  let rhoC : State (psdSupportIndex sigma hSigma) :=
    psdSupportCompressedState rho hSigma hSupport
  let sigmaC : CMatrix (psdSupportIndex sigma hSigma) :=
    psdSupportCompress sigma hSigma sigma
  have hSigmaC : sigmaC.PosDef := by
    simpa [sigmaC] using psdSupportCompressedState_reference_posDef hSigma
  exact
    -rhoC.vonNeumann -
      ((rhoC.matrix * psdLog sigmaC hSigmaC).trace.re / Real.log 2)

/-- Source-facing extended-real trace-log PSD-reference relative entropy.

This is the Khatri--Wilde/Tomamichel support convention: the trace-log finite
branch is used when `rho` is supported by `sigma`; otherwise the value is
`+infty`. -/
noncomputable def relativeEntropyPSDReferenceTraceLogE
    (rho : State a) (sigma : CMatrix a) (hSigma : sigma.PosSemidef) : EReal := by
  classical
  exact
    if hSupport : Matrix.Supports rho.matrix sigma then
      (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport : EReal)
    else
      (⊤ : EReal)

/-- Canonical state-state quantum relative entropy as an extended real, using
the trace-log support convention. -/
noncomputable def relativeEntropy (rho sigma : State a) : EReal :=
  relativeEntropyPSDReferenceTraceLogE rho sigma.matrix sigma.pos

@[simp]
theorem relativeEntropyPSDReferenceTraceLogE_eq_top_of_not_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : ¬ Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceTraceLogE rho sigma hSigma = (⊤ : EReal) := by
  simp [relativeEntropyPSDReferenceTraceLogE, hSupport]

@[simp]
theorem relativeEntropyPSDReferenceTraceLogE_eq_coe_of_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceTraceLogE rho sigma hSigma =
      (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport : EReal) := by
  simp [relativeEntropyPSDReferenceTraceLogE, hSupport]





@[simp]
theorem relativeEntropy_eq_top_of_not_supports
    (rho sigma : State a) (hSupport : ¬ Matrix.Supports rho.matrix sigma.matrix) :
    rho.relativeEntropy sigma = (⊤ : EReal) := by
  simp [relativeEntropy, hSupport]

@[simp]
theorem relativeEntropy_eq_coe_of_supports
    (rho sigma : State a) (hSupport : Matrix.Supports rho.matrix sigma.matrix) :
    rho.relativeEntropy sigma =
      (relativeEntropyPSDReferenceTraceLogFinite rho sigma.matrix sigma.pos hSupport : EReal) := by
  simp [relativeEntropy, hSupport]



end State

variable {a : Type u} [Fintype a] [DecidableEq a]

omit [DecidableEq a] in
theorem supports_real_smul_left
    {M N : CMatrix a} (c : ℝ) (hM : Matrix.Supports M N) :
    Matrix.Supports (c • M) N := by
  intro v hv
  simp [Matrix.smul_mulVec, hM v hv]

/-- Finite branch of Tomamichel's source-domain quantum divergence.

For a nonzero PSD operator `rho` supported by the PSD reference `sigma`, this is
the source trace-normalized value.  It is implemented through the normalized
state `rho / Tr rho` plus the trace-scaling correction, avoiding a separate
singular matrix-log API while keeping the same mathematical value. -/
def relativeEntropyPSDTraceLogFinite
    (rho sigma : CMatrix a) (hRho : rho.PosSemidef) (hRho_ne : rho ≠ 0)
    (hSigma : sigma.PosSemidef) (hSupport : Matrix.Supports rho sigma) : ℝ := by
  classical
  let hRhoTr : 0 < rho.trace.re :=
    State.posSemidef_trace_pos_of_ne_zero hRho hRho_ne
  let rhoNorm : State a := State.normalizePSD rho hRho hRhoTr.ne'
  have hSupportNorm : Matrix.Supports rhoNorm.matrix sigma := by
    simpa [rhoNorm, State.normalizePSD] using
      supports_real_smul_left ((rho.trace.re)⁻¹ : ℝ) hSupport
  exact
    log2 rho.trace.re +
      State.relativeEntropyPSDReferenceTraceLogFinite
        rhoNorm sigma hSigma hSupportNorm

/-- Source-exact extended-real quantum divergence for nonzero PSD operators.

This matches Tomamichel's Definition `df:rel`: the finite trace-log branch is
used when `rho` is supported by `sigma`, and the value is `+infty` otherwise. -/
def relativeEntropyPSDTraceLogE
    (rho sigma : CMatrix a) (hRho : rho.PosSemidef) (hRho_ne : rho ≠ 0)
    (hSigma : sigma.PosSemidef) : EReal := by
  classical
  exact
    if hSupport : Matrix.Supports rho sigma then
      (relativeEntropyPSDTraceLogFinite rho sigma hRho hRho_ne hSigma hSupport : EReal)
    else
      (⊤ : EReal)

@[simp]
theorem relativeEntropyPSDTraceLogE_eq_top_of_not_supports
    (rho sigma : CMatrix a) (hRho : rho.PosSemidef) (hRho_ne : rho ≠ 0)
    (hSigma : sigma.PosSemidef) (hSupport : ¬ Matrix.Supports rho sigma) :
    relativeEntropyPSDTraceLogE rho sigma hRho hRho_ne hSigma = (⊤ : EReal) := by
  simp [relativeEntropyPSDTraceLogE, hSupport]

@[simp]
theorem relativeEntropyPSDTraceLogE_eq_coe_of_supports
    (rho sigma : CMatrix a) (hRho : rho.PosSemidef) (hRho_ne : rho ≠ 0)
    (hSigma : sigma.PosSemidef) (hSupport : Matrix.Supports rho sigma) :
    relativeEntropyPSDTraceLogE rho sigma hRho hRho_ne hSigma =
      (relativeEntropyPSDTraceLogFinite rho sigma hRho hRho_ne hSigma hSupport : EReal) := by
  simp [relativeEntropyPSDTraceLogE, hSupport]





end

end QIT


