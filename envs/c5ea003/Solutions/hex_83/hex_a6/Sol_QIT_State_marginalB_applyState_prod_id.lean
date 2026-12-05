-- Prove2me | solution 1 for QIT.State.marginalB_applyState_prod_id
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:09.673926+00:00
-- url     : https://prove2.me/submissions/bc6f9fe6-b20e-4d3f-8f87-f4e11f76a297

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
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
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
import Theorems.hex_9e.hex_82.Thm_QIT_MatrixMap_kron_idChannel_apply_slice

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Source-shaped diamond trace distance for finite channels

This module supplies the finite-dimensional channel-difference and
diamond-distance-shaped API needed by the post-selection route.  The numerical
quantity is specialized to the finite-dimensional source statement: the
reference system is a copy of the input system, matching the CKR observation
that the supremum in the diamond norm is attained at input dimension.
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w x

noncomputable section

namespace QIT.MatrixMap

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]



























variable (a b)





variable {a b}















































































section BlockCompression

variable {ι : Type x} {β : Type w} [Fintype ι] [DecidableEq ι]
variable [Fintype β] [DecidableEq β]













end BlockCompression

section SumInrCompression

variable {α : Type u} [Fintype α] [DecidableEq α]













end SumInrCompression

section SumInrBlockCompression

variable {extra : Type u} {α : Type v}
variable [Fintype extra] [DecidableEq extra] [Fintype α] [DecidableEq α]













end SumInrBlockCompression

section SumInrTraceDiscard

variable {r : Type u} {α : Type v} {β : Type w}
variable [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]



















end SumInrTraceDiscard











section ReferenceIsometryChannel

variable {r₁ : Type w} {r₂ : Type x}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]



















end ReferenceIsometryChannel

variable {κ : Type x} [Fintype κ]









end QIT.MatrixMap

namespace QIT.ReferenceIsometry

variable {α : Type u} {β : Type v}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]



end QIT.ReferenceIsometry

namespace QIT.Channel

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]





























































end QIT.Channel

end

open QIT
open QIT.State

theorem solution {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (ρ : State (Prod a b)) (D : Channel a c) :
    ((D.prod (Channel.idChannel b)).applyState ρ).marginalB = ρ.marginalB := by
  apply State.ext
  change partialTraceA (a := c) (b := b)
      (MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix) =
    partialTraceA (a := a) (b := b) ρ.matrix
  ext j j'
  simp only [partialTraceA]
  let S : CMatrix a := fun i i' => ρ.matrix (i, j) (i', j')
  have htrace :
      (D.map S).trace = S.trace :=
    D.tracePreserving S
  calc
    ∑ i : c, MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix (i, j) (i, j') =
        ∑ i : c, D.map S i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa [S] using
            (MatrixMap.kron_idChannel_apply_slice (a := a) (b := c) (r := b)
              (Φ := D.map) (X := ρ.matrix) (br := (i, j)) (br' := (i, j')))
    _ = ∑ i : a, ρ.matrix (i, j) (i, j') := by
          simpa [S, Matrix.trace] using htrace
