-- Prove2me | solution 1 for QIT.ReferenceIsometry.overlap_applyPureVector
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:24.941392+00:00
-- url     : https://prove2.me/submissions/6c7563c7-426e-4d47-8a72-89d3ffadadd9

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
# Reference-system isometries

This module fixes the matrix convention for an isometry acting only on a
purifying reference register. The source-system convention follows the
purification equivalence route registered from [Wilde2011Qst,
qit-notes.tex:10320-10338] and [Gour2024Resources, BookQRT.tex:2051-2069]:
two purifications of the same target state are compared by an isometry on the
reference system.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section



namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

variable (V : ReferenceIsometry r₁ r₂)

/-- Entrywise orthonormal-column form of `Vᴴ * V = 1`. -/
theorem sum_mul_star (i j : r₁) :
    (Finset.univ.sum fun k : r₂ => V.matrix k i * star (V.matrix k j)) =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun V.isometry j) i
  simpa [Matrix.mul_apply, Matrix.conjTranspose, Matrix.one_apply, eq_comm, mul_comm] using h



variable {r₃ : Type w} [Fintype r₃] [DecidableEq r₃]



































/-- The amplitude of `applyPureVector` unfolds to `applyAmp`. -/
theorem applyPureVector_amp [Fintype a] [DecidableEq a] (Ψ : PureVector (Prod r₁ a)) :
    (V.applyPureVector Ψ).amp = V.applyAmp Ψ.amp :=
  rfl













variable {r₃ : Type*} {r₄ : Type*}
variable [Fintype r₃] [DecidableEq r₃] [Fintype r₄] [DecidableEq r₄]









end ReferenceIsometry

end

end QIT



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

theorem solution (V : ReferenceIsometry r₁ r₂)
    (Ψ Φ : PureVector (Prod r₁ a)) :
    (V.applyPureVector Ψ).overlap (V.applyPureVector Φ) = Ψ.overlap Φ := by
  classical
  have hsum :
      (∑ k : r₂, ∑ z : a, ∑ i : r₁, ∑ j : r₁,
        V.matrix k j *
          (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) =
        ∑ i : r₁, ∑ z : a, Φ.amp (i, z) * star (Ψ.amp (i, z)) := by
    let F : r₂ → a → ℂ := fun k z =>
      ∑ i : r₁, ∑ j : r₁,
        V.matrix k j *
          (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))
    change (∑ k : r₂, ∑ z : a, F k z) =
      ∑ i : r₁, ∑ z : a, Φ.amp (i, z) * star (Ψ.amp (i, z))
    rw [show (∑ k : r₂, ∑ z : a, F k z) = ∑ z : a, ∑ k : r₂, F k z by
      simpa using (Finset.sum_comm :
        (∑ k : r₂, ∑ z : a, F k z) = ∑ z : a, ∑ k : r₂, F k z)]
    rw [show (∑ i : r₁, ∑ z : a, Φ.amp (i, z) * star (Ψ.amp (i, z))) =
        ∑ z : a, ∑ i : r₁, Φ.amp (i, z) * star (Ψ.amp (i, z)) by
      simpa using (Finset.sum_comm :
        (∑ i : r₁, ∑ z : a, Φ.amp (i, z) * star (Ψ.amp (i, z))) =
          ∑ z : a, ∑ i : r₁, Φ.amp (i, z) * star (Ψ.amp (i, z)))]
    refine Finset.sum_congr rfl ?_
    intro z _
    let G : r₂ → r₁ → ℂ := fun k i =>
      ∑ j : r₁,
        V.matrix k j *
          (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))
    change (∑ k : r₂, ∑ i : r₁, G k i) =
      ∑ i : r₁, Φ.amp (i, z) * star (Ψ.amp (i, z))
    rw [show (∑ k : r₂, ∑ i : r₁, G k i) = ∑ i : r₁, ∑ k : r₂, G k i by
      simpa using (Finset.sum_comm :
        (∑ k : r₂, ∑ i : r₁, G k i) = ∑ i : r₁, ∑ k : r₂, G k i)]
    refine Finset.sum_congr rfl ?_
    intro i _
    let H : r₂ → r₁ → ℂ := fun k j =>
      V.matrix k j *
        (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))
    change (∑ k : r₂, ∑ j : r₁, H k j) =
      Φ.amp (i, z) * star (Ψ.amp (i, z))
    rw [show (∑ k : r₂, ∑ j : r₁, H k j) = ∑ j : r₁, ∑ k : r₂, H k j by
      simpa using (Finset.sum_comm :
        (∑ k : r₂, ∑ j : r₁, H k j) = ∑ j : r₁, ∑ k : r₂, H k j)]
    rw [Finset.sum_eq_single i]
    · have hfactor :
          (∑ k : r₂,
            V.matrix k i *
              (Φ.amp (i, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) =
            (∑ k : r₂, V.matrix k i * star (V.matrix k i)) *
              (Φ.amp (i, z) * star (Ψ.amp (i, z))) := by
        calc
          (∑ k : r₂,
            V.matrix k i *
              (Φ.amp (i, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) =
              ∑ k : r₂,
                (V.matrix k i * star (V.matrix k i)) *
                  (Φ.amp (i, z) * star (Ψ.amp (i, z))) := by
                refine Finset.sum_congr rfl ?_
                intro k _
                ring
          _ = (∑ k : r₂, V.matrix k i * star (V.matrix k i)) *
              (Φ.amp (i, z) * star (Ψ.amp (i, z))) := by
                rw [Finset.sum_mul]
      change
        (∑ k : r₂,
          V.matrix k i *
            (Φ.amp (i, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) =
          Φ.amp (i, z) * star (Ψ.amp (i, z))
      rw [hfactor, V.sum_mul_star i i]
      simp
    · intro j _ hj
      have hfactor :
          (∑ k : r₂,
            V.matrix k j *
              (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) =
            (∑ k : r₂, V.matrix k j * star (V.matrix k i)) *
              (Φ.amp (j, z) * star (Ψ.amp (i, z))) := by
        calc
          (∑ k : r₂,
            V.matrix k j *
              (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) =
              ∑ k : r₂,
                (V.matrix k j * star (V.matrix k i)) *
                  (Φ.amp (j, z) * star (Ψ.amp (i, z))) := by
                refine Finset.sum_congr rfl ?_
                intro k _
                ring
          _ = (∑ k : r₂, V.matrix k j * star (V.matrix k i)) *
              (Φ.amp (j, z) * star (Ψ.amp (i, z))) := by
                rw [Finset.sum_mul]
      change
        (∑ k : r₂,
          V.matrix k j *
            (Φ.amp (j, z) * (star (V.matrix k i) * star (Ψ.amp (i, z))))) = 0
      rw [hfactor, V.sum_mul_star j i]
      simp [hj]
    · intro hi
      simp at hi
  simp [PureVector.overlap, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_comm]
  conv_lhs =>
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
  conv_rhs =>
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
  exact hsum
