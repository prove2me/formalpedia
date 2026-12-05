-- Prove2me | Theorems.hex_35.hex_8f.Thm_QIT_State_squaredFidelity_le_applyState_squaredFidelity
-- name    : QIT.State.squaredFidelity_le_applyState_squaredFidelity
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:48:21.768879+00:00
-- url     : https://prove2.me/theorems/358fef1f-94b7-5916-8b0e-d5e7c961eb3f
-- title:
--   Squared fidelity cannot decrease under a finite-dimensional channel
-- statement:
--   Squared fidelity cannot decrease under a finite-dimensional channel.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Uhlmann.lean#L774-L836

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

namespace QIT.PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]





































end QIT.PureVector

namespace QIT.ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]



end QIT.ReferenceIsometry

open QIT
open QIT.State

variable {r : Type v}
variable [Fintype r] [DecidableEq r]
variable {a : Type u}
variable [Fintype a] [DecidableEq a]



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem QIT.State.squaredFidelity_le_applyState_squaredFidelity
    (Φ : Channel a b) (ρ σ : State a) :
    ρ.squaredFidelity σ ≤
      (Φ.applyState ρ).squaredFidelity (Φ.applyState σ) := by sorry
