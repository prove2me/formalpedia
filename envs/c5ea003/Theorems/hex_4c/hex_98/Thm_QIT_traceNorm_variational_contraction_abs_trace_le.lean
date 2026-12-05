-- Prove2me | Theorems.hex_4c.hex_98.Thm_QIT_traceNorm_variational_contraction_abs_trace_le
-- name    : QIT.traceNorm_variational_contraction_abs_trace_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:44:51.984922+00:00
-- url     : https://prove2.me/theorems/4c98d9d4-54e0-52ed-a043-067891f6ff93
-- title:
--   The trace-norm variational upper bound for contractions
-- statement:
--   The trace-norm variational upper bound for contractions.
--
--   This extends `traceNorm_variational_unitary_abs_trace_le` from unitary test
--   matrices to arbitrary finite-dimensional contractions, stated as `KᴴK ≤ I` in
--   the matrix order.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/TraceNorm/Variational.lean#L392-L459

import Definitions.hex_6f.hex_d6.Def_QIT_States_TraceNorm_Variational
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Trace-norm variational witness

This module proves the finite-dimensional trace-norm variational route:
existence of an attaining matrix unitary, the universal upper bound for every
matrix unitary, and the `ReferenceUnitary` squared repackaging used downstream
by the Uhlmann leaf.
-/



open scoped ComplexOrder MatrixOrder

open Matrix

namespace Complex



end Complex

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]

theorem QIT.traceNorm_variational_contraction_abs_trace_le
    (M K : CMatrix a) (hK : Kᴴ * K ≤ 1) :
    Complex.abs ((M * K).trace) ≤ traceNorm M := by sorry
