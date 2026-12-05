-- Prove2me | Theorems.hex_6f.hex_8b.Thm_QIT_ReferenceIsometry_overlap_applyPureVector
-- name    : QIT.ReferenceIsometry.overlap_applyPureVector
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:29:21.64618+00:00
-- url     : https://prove2.me/theorems/6f8bed1e-4ca5-5c29-814a-16aa0f02698a
-- title:
--   A reference-side isometry preserves pure-vector overlaps
-- statement:
--   A reference-side isometry preserves pure-vector overlaps.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Uhlmann.lean#L46-L155

import Definitions.hex_28.hex_df.Def_QIT_States_Purification_Uhlmann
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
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
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/











/-!
# Uhlmann theorem for canonical purifications

This module proves the canonical-purification Uhlmann route registered from
[Wilde2011Qst, qit-notes.tex:15060-15093] and the overlap-to-trace calculation
from [Wilde2011Qst, qit-notes.tex:15114-15127].  It uses the local
`State.squaredFidelity` convention and the trace-norm variational bridge from
`QIT.States.TraceNorm.Variational`.
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u
universe v
universe w



open QIT
open QIT.ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type*}
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]

theorem QIT.ReferenceIsometry.overlap_applyPureVector (V : ReferenceIsometry r₁ r₂)
    (Ψ Φ : PureVector (Prod r₁ a)) :
    (V.applyPureVector Ψ).overlap (V.applyPureVector Φ) = Ψ.overlap Φ := by sorry
