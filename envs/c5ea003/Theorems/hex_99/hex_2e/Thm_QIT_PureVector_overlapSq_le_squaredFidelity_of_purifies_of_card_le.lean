-- Prove2me | Theorems.hex_99.hex_2e.Thm_QIT_PureVector_overlapSq_le_squaredFidelity_of_purifies_of_card_le
-- name    : QIT.PureVector.overlapSq_le_squaredFidelity_of_purifies_of_card_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:45:37.17167+00:00
-- url     : https://prove2.me/theorems/992eb074-7f20-51bf-89be-be774d3d68f5
-- title:
--   Any two purifications on a sufficiently large common reference have squared
-- statement:
--   Any two purifications on a sufficiently large common reference have squared
--   overlap bounded by the squared fidelity of their target states.
--
--   This is the "only if" side of Uhlmann's variational characterization, stated
--   for arbitrary purifications rather than only canonical purifications.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Uhlmann.lean#L461-L521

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



namespace QIT.ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type*}
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]





end QIT.ReferenceIsometry

namespace QIT.MatrixMap

variable {κ : Type w}
variable [Fintype κ] [DecidableEq κ]
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]







end QIT.MatrixMap

namespace QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]







end QIT.State

open QIT
open QIT.PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

theorem QIT.PureVector.overlapSq_le_squaredFidelity_of_purifies_of_card_le
    {Ψ Φ : PureVector (Prod r a)} {ρ σ : State a}
    (hΨ : Ψ.Purifies ρ) (hΦ : Φ.Purifies σ)
    (hcard : Fintype.card a ≤ Fintype.card r) :
    Ψ.overlapSq Φ ≤ ρ.squaredFidelity σ := by sorry
