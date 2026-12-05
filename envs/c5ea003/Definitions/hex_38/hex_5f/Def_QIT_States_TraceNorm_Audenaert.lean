-- Prove2me | Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
-- name    : QIT_States_TraceNorm_Audenaert
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:01:07.618294+00:00
-- url     : https://prove2.me/theorems/385fb2ef-65c5-5cc1-83c6-98a720722c86
-- title:
--   Audenaert fractional-power resolvent API
-- statement:
--   This module packages the mathlib CFC existential-measure representation for
--   finite complex matrices and adds the resolvent bridge used in Audenaert's
--   Appendix A argument.  The measure theorem is intentionally restricted to
--   `p ∈ (0, 1)`; the endpoint facts for `0` and `1` are exposed separately.
--
--   The source proof uses this fractional-power/resolvent reduction before the
--   block-decomposition positivity argument
--   [Audenaert2006QuantumChernoff, audenaert-2006-quantum-chernoff.tex:478-550].
--
--   CFC integrand used by mathlib's existential fractional-power representation. The finite-dimensional resolvent form of the CFC integrand.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/TraceNorm/Audenaert.lean

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Fintype.Basic
import Definitions.hex_ee.hex_7f.Def_QIT_States_TraceNorm_Spectral
import Definitions.hex_50.hex_f3.Def_QIT_Util_BlockMatrix

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/


















/-!
# Audenaert fractional-power resolvent API

This module packages the mathlib CFC existential-measure representation for
finite complex matrices and adds the resolvent bridge used in Audenaert's
Appendix A argument.  The measure theorem is intentionally restricted to
`p ∈ (0, 1)`; the endpoint facts for `0` and `1` are exposed separately.

The source proof uses this fractional-power/resolvent reduction before the
block-decomposition positivity argument
[Audenaert2006QuantumChernoff, audenaert-2006-quantum-chernoff.tex:478-550].
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator
open Matrix MeasureTheory Set intervalIntegral

namespace QIT

universe u v

noncomputable section

noncomputable local instance cMatrixCStarAlgebra
    {a : Type u} [Fintype a] [DecidableEq a] : CStarAlgebra (CMatrix a) := {}

noncomputable instance cMatrixContinuousENorm
    {a : Type u} [Fintype a] [DecidableEq a] : ContinuousENorm (CMatrix a) :=
  SeminormedAddGroup.toContinuousENorm

noncomputable instance cMatrixENormedAddMonoid
    {a : Type u} [Fintype a] [DecidableEq a] : ENormedAddMonoid (CMatrix a) :=
  NormedAddGroup.toENormedAddMonoid

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- CFC integrand used by mathlib's existential fractional-power representation. -/
def audenaertRpowIntegrand (p r : ℝ) (A : CMatrix a) : CMatrix a :=
  cfcₙ (Real.rpowIntegrand₀₁ p r) A

/-- The finite-dimensional resolvent form of the CFC integrand. -/
def audenaertResolventIntegrand (p r : ℝ) (A : CMatrix a) : CMatrix a :=
  r ^ (p - 1) • (A * (A + r • (1 : CMatrix a))⁻¹)

















































































































































namespace HypothesisTesting
namespace Audenaert



end Audenaert
end HypothesisTesting

end

end QIT


