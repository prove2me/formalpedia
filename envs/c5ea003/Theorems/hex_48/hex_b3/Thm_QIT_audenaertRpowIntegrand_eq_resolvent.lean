-- Prove2me | Theorems.hex_48.hex_b3.Thm_QIT_audenaertRpowIntegrand_eq_resolvent
-- name    : QIT.audenaertRpowIntegrand_eq_resolvent
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:33:34.030211+00:00
-- url     : https://prove2.me/theorems/48b3de1e-d048-52db-a201-ed9b69d402cb
-- title:
--   Explicit bridge from the CFC integrand to Audenaert's resolvent form
-- statement:
--   Explicit bridge from the CFC integrand to Audenaert's resolvent form.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/TraceNorm/Audenaert.lean#L1053-L1102

import Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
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

open QIT

universe u v









variable {a : Type u} [Fintype a] [DecidableEq a]

theorem QIT.audenaertRpowIntegrand_eq_resolvent {p r : ℝ} {A : CMatrix a}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) (hA : A.PosSemidef) :
    audenaertRpowIntegrand p r A = audenaertResolventIntegrand p r A := by sorry
