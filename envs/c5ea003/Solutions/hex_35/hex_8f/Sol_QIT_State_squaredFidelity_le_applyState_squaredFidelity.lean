-- Prove2me | solution 1 for QIT.State.squaredFidelity_le_applyState_squaredFidelity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:30.479497+00:00
-- url     : https://prove2.me/submissions/57bf9544-8f81-463c-9c8a-3b37e984176f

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
import Theorems.hex_99.hex_2e.Thm_QIT_PureVector_overlapSq_le_squaredFidelity_of_purifies_of_card_le
import Theorems.hex_6f.hex_8b.Thm_QIT_ReferenceIsometry_overlap_applyPureVector
import Theorems.hex_db.hex_f1.Thm_QIT_State_squaredFidelity_le_marginalA_squaredFidelity
import Theorems.hex_4a.hex_ff.Thm_QIT_traceNorm_variational_exists_unitary_abs_trace
import Theorems.hex_96.hex_16.Thm_QIT_traceNorm_variational_unitary_abs_trace_le

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Finite-dimensional states

Density states are positive semidefinite complex matrices with trace one.
Product states are represented by Kronecker products, matching tensor-product
state notation in the source material [Tomamichel2015FiniteResources,
prelim.tex:38-43], product-state usage in [Wilde2011Qst,
qit-notes.tex:7294-7299], and IID factorization in [Wilde2011Qst,
qit-notes.tex:1888-1920].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section



namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



/-- A normalized finite-dimensional state has a nonempty index type. -/
theorem nonempty (rho : State a) : Nonempty a := by
  classical
  by_contra h
  haveI : IsEmpty a := not_nonempty_iff.mp h
  have htrace := rho.trace_eq_one
  simp [Matrix.trace] at htrace































/-! The identity tensor matrix is a state-level building block used by
conditional entropy definitions. -/



















variable [Fintype c] [DecidableEq c]

































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Quantum fidelity

Root fidelity in the closed form F(ρ,σ) = ‖√ρ √σ‖₁, using the local
`State.sqrtMatrix` and the trace norm from `QIT.States.TraceNorm.Distance`. This module
also records the squared-fidelity convention F(ρ,σ)^2 used by the
Wilde/Tomamichel Uhlmann route. The squared API is only a convention layer; it
does not prove Uhlmann's theorem, Fuchs-van de Graaf, monotonicity, symmetry, or
spectral trace-norm facts.
-/

section

open scoped ComplexOrder MatrixOrder

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]











/-- Squared fidelity unfolds to the squared trace norm of the sqrt product. -/
theorem State.squaredFidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix_sq (ρ σ : State a) :
    ρ.squaredFidelity σ = (traceNorm (ρ.sqrtMatrix * σ.sqrtMatrix)) ^ 2 :=
  rfl







end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Canonical purification

The canonical purification of a density state built from its positive
semidefinite square root and a maximally entangled vector, following the
canonical square-root construction registered from [Wilde2011Qst,
qit-notes.tex:10238-10290] and [Gour2024Resources, BookQRT.tex:2051-2069].
The reference system is the first factor of `Prod a a`, traced out by
`partialTraceA`, matching the convention in `QIT.States.Purification.Predicate`.
-/

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State







/-- The canonical purification purifies `ρ`. -/
theorem canonicalPurification_purifies (ρ : State a) :
    ρ.canonicalPurification.Purifies ρ := by
  rw [PureVector.purifies_iff, PureVector.state_matrix]
  exact canonicalPurification_matrix ρ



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
# Reference-system isometries

This module fixes the matrix convention for an isometry acting only on a
purifying reference register. The source-system convention follows the
purification equivalence route registered from [Wilde2011Qst,
qit-notes.tex:10320-10338] and [Gour2024Resources, BookQRT.tex:2051-2069]:
two purifications of the same target state are compared by an isometry on the
reference system.
-/

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section



namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

variable (V : ReferenceIsometry r₁ r₂)





variable {r₃ : Type w} [Fintype r₃] [DecidableEq r₃]

















/-- Applying a right-reference isometry to amplitudes matches conjugating the
right reference blocks of the rank-one matrix. -/
theorem rankOne_applyAmpRight (ψ : Prod a r₁ -> Complex) :
    rankOneMatrix (V.applyAmpRight ψ) = V.applyMatrixRight (rankOneMatrix ψ) := by
  ext x y
  simp [rankOneMatrix, applyAmpRight, applyMatrixRight, rightBlock, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]









/-- Tracing out the left factor after a right-reference isometry conjugates the
right marginal by the isometry. -/
theorem partialTraceA_applyMatrixRight [Fintype a] (X : CMatrix (Prod a r₁)) :
    partialTraceA (a := a) (b := r₂) (V.applyMatrixRight X) =
      V.matrix * partialTraceA (a := a) (b := r₁) X * Matrix.conjTranspose V.matrix := by
  ext x y
  simp [partialTraceA, applyMatrixRight, rightBlock, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]















/-- Right-reference pure-vector action matches `applyMatrixRight` on states. -/
theorem rankOne_applyPureVectorRight [Fintype a] [DecidableEq a]
    (Ψ : PureVector (Prod a r₁)) :
    (V.applyPureVectorRight Ψ).state.matrix = V.applyMatrixRight Ψ.state.matrix := by
  rw [PureVector.state_matrix, PureVector.state_matrix]
  exact V.rankOne_applyAmpRight Ψ.amp



/-- A reference isometry preserves the target state purified by a pure vector. -/
theorem applyPureVector_purifies [Fintype a] [DecidableEq a]
    {Ψ : PureVector (Prod r₁ a)} {ρ : State a} (hΨ : Ψ.Purifies ρ) :
    (V.applyPureVector Ψ).Purifies ρ := by
  rw [PureVector.purifies_iff]
  rw [PureVector.state_matrix]
  change partialTraceA (a := r₂) (b := a) (rankOneMatrix (V.applyAmp Ψ.amp)) = ρ.matrix
  rw [V.rankOne_applyAmp]
  rw [V.partialTraceA_applyMatrix]
  exact hΨ

variable {r₃ : Type*} {r₄ : Type*}
variable [Fintype r₃] [DecidableEq r₃] [Fintype r₄] [DecidableEq r₄]









end ReferenceIsometry

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Reference-system unitaries and pure-vector overlaps

This module supplies the local reference-unitary and overlap API needed for the
Uhlmann route registered from [Wilde2011Qst, qit-notes.tex:15060-15093] and the
trace-norm variational source claim [Wilde2011Qst, qit-notes.tex:14119-14127].
It only packages the unitary action and overlap convention; it does not state
the trace-norm variational theorem or Uhlmann's theorem.
-/

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section



namespace ReferenceUnitary

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r]

variable (U : ReferenceUnitary r)





variable [Fintype a] [DecidableEq a]







end ReferenceUnitary

namespace PureVector

variable {a : Type u}
variable [Fintype a] [DecidableEq a]







/-- The squared overlap definition unfolds to `Complex.normSq`. -/
theorem overlapSq_eq_normSq (Ψ Φ : PureVector a) :
    Ψ.overlapSq Φ = Complex.normSq (Ψ.overlap Φ) :=
  rfl



end PureVector

end

end QIT

end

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

section

open scoped ComplexOrder MatrixOrder

open Matrix

namespace Complex



end Complex

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem complex_normSq_le_sq_of_abs_le {z : ℂ} {r : ℝ}
    (h : Complex.abs z ≤ r) :
    Complex.normSq z ≤ r ^ 2 := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hnorm : ‖z‖ ≤ r := h
  have hr : 0 ≤ r := hz.trans hnorm
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_le_sq₀ hz hr).2 hnorm























































namespace State



end State























namespace ReferenceIsometry

universe w

variable {b : Type v} [Fintype b] [DecidableEq b]






end ReferenceIsometry



/-- The trace-norm variational maximum can be attained by a `ReferenceUnitary`
in the transposed matrix convention used by the Uhlmann route. -/
theorem traceNorm_variational_exists_referenceUnitary_sq (M : CMatrix a) :
    ∃ U : ReferenceUnitary a,
      Complex.normSq ((M * Matrix.transpose U.matrix).trace) = (traceNorm M) ^ 2 := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace M
  let V : ReferenceUnitary a := ⟨Matrix.UnitaryGroup.transpose U⟩
  refine ⟨V, ?_⟩
  have hAbs :
      Complex.abs ((M * Matrix.transpose V.matrix).trace) = traceNorm M := by
    simpa [V] using hU
  simp [Complex.normSq_eq_norm_sq, hAbs]

/-- Every `ReferenceUnitary` gives a squared trace expression bounded by the
squared trace norm, in the transposed matrix convention used downstream. -/
theorem traceNorm_variational_referenceUnitary_sq_le
    (M : CMatrix a) (U : ReferenceUnitary a) :
    Complex.normSq ((M * Matrix.transpose U.matrix).trace) ≤ (traceNorm M) ^ 2 := by
  classical
  have hAbs :
      Complex.abs ((M * Matrix.transpose U.matrix).trace) ≤ traceNorm M := by
    simpa using traceNorm_variational_unitary_abs_trace_le M
      (Matrix.UnitaryGroup.transpose U.matrix)
  exact complex_normSq_le_sq_of_abs_le hAbs

end

end QIT

end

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

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u
universe v
universe w

noncomputable section

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type*}
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]



/-- A reference-side isometry preserves squared pure-vector overlaps. -/
theorem overlapSq_applyPureVector (V : ReferenceIsometry r₁ r₂)
    (Ψ Φ : PureVector (Prod r₁ a)) :
    (V.applyPureVector Ψ).overlapSq (V.applyPureVector Φ) = Ψ.overlapSq Φ := by
  rw [PureVector.overlapSq_eq_normSq, PureVector.overlapSq_eq_normSq,
    V.overlap_applyPureVector Ψ Φ]

end ReferenceIsometry

namespace MatrixMap

variable {κ : Type w}
variable [Fintype κ] [DecidableEq κ]
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





/-- The output marginal of the Stinespring lift is the original Kraus-map
output. -/
theorem marginalA_marginalB_applyPureVectorRight_krausStinespringIsometry
    {r : Type _} [Fintype r] [DecidableEq r]
    (K : κ → Matrix b a ℂ) (hTP : IsTracePreserving (ofKraus K))
    {Ψ : PureVector (Prod r a)} {ρ : State a} (hΨ : Ψ.Purifies ρ) :
    ((krausStinespringIsometry K hTP).applyPureVectorRight Ψ).state.marginalB.marginalA.matrix =
      ofKraus K ρ.matrix := by
  let V := krausStinespringIsometry K hTP
  change
    partialTraceB (a := b) (b := κ)
      (partialTraceA (a := r) (b := Prod b κ)
        ((V.applyPureVectorRight Ψ).state.matrix)) =
      ofKraus K ρ.matrix
  rw [V.rankOne_applyPureVectorRight]
  rw [V.partialTraceA_applyMatrixRight]
  rw [hΨ]
  exact partialTraceB_krausStinespringIsometry K hTP ρ.matrix

end MatrixMap

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The canonical-purification overlap after a reference unitary is the trace
of `√ρ * √σ * Uᵀ`. -/
theorem canonicalPurification_overlap_applyReferenceUnitary_eq_trace
    (ρ σ : State a) (U : ReferenceUnitary a) :
    ρ.canonicalPurification.overlap (U.applyPureVector σ.canonicalPurification) =
      (ρ.sqrtMatrix * σ.sqrtMatrix * Matrix.transpose U.matrix).trace := by
  classical
  simp [PureVector.overlap, State.canonicalPurification, State.canonicalPurificationAmp,
    ReferenceUnitary.applyPureVector, ReferenceUnitary.toReferenceIsometry,
    ReferenceIsometry.applyPureVector, ReferenceIsometry.applyAmp, Matrix.trace,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose, Finset.mul_sum, mul_assoc,
    ρ.sqrtMatrix_isHermitian.apply]
  conv_lhs =>
    rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [mul_comm]

/-- Squared canonical-purification overlaps unfold to the squared trace
expression used by the trace-norm variational bridge. -/
theorem canonicalPurification_overlapSq_applyReferenceUnitary_eq_normSq_trace
    (ρ σ : State a) (U : ReferenceUnitary a) :
    ρ.canonicalPurification.overlapSq (U.applyPureVector σ.canonicalPurification) =
      Complex.normSq ((ρ.sqrtMatrix * σ.sqrtMatrix * Matrix.transpose U.matrix).trace) := by
  rw [PureVector.overlapSq_eq_normSq]
  rw [canonicalPurification_overlap_applyReferenceUnitary_eq_trace]

/-- Canonical-purification form of Uhlmann's theorem: squared fidelity is
attained by some reference unitary and bounds every reference-unitary overlap. -/
theorem exists_referenceUnitary_canonicalPurification_overlapSq_eq_squaredFidelity
    (ρ σ : State a) :
    ∃ U : ReferenceUnitary a,
      ρ.squaredFidelity σ =
        ρ.canonicalPurification.overlapSq (U.applyPureVector σ.canonicalPurification) ∧
      ∀ V : ReferenceUnitary a,
        ρ.canonicalPurification.overlapSq (V.applyPureVector σ.canonicalPurification) ≤
      ρ.squaredFidelity σ := by
  classical
  obtain ⟨U, hU⟩ :=
    traceNorm_variational_exists_referenceUnitary_sq (ρ.sqrtMatrix * σ.sqrtMatrix)
  refine ⟨U, ?_, ?_⟩
  · rw [canonicalPurification_overlapSq_applyReferenceUnitary_eq_normSq_trace, hU,
      State.squaredFidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix_sq]
  · intro V
    rw [canonicalPurification_overlapSq_applyReferenceUnitary_eq_normSq_trace,
      State.squaredFidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix_sq]
    exact traceNorm_variational_referenceUnitary_sq_le (ρ.sqrtMatrix * σ.sqrtMatrix) V

end State

namespace PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]



/-- Relabeling both pure vectors preserves their overlap. -/
theorem overlap_reindex {β : Type w} [Fintype β] [DecidableEq β]
    (Ψ Φ : PureVector a) (e : a ≃ β) :
    (Ψ.reindex e).overlap (Φ.reindex e) = Ψ.overlap Φ := by
  classical
  simpa [PureVector.overlap] using
    Fintype.sum_equiv e.symm
    (fun j : β => star (Ψ.amp (e.symm j)) * Φ.amp (e.symm j))
    (fun i : a => star (Ψ.amp i) * Φ.amp i)
    (by intro j; simp)

/-- Relabeling both pure vectors preserves squared overlap. -/
theorem overlapSq_reindex {β : Type w} [Fintype β] [DecidableEq β]
    (Ψ Φ : PureVector a) (e : a ≃ β) :
    (Ψ.reindex e).overlapSq (Φ.reindex e) = Ψ.overlapSq Φ := by
  rw [PureVector.overlapSq_eq_normSq, PureVector.overlapSq_eq_normSq,
    overlap_reindex]



















/-- Any two purifications have squared overlap bounded by the squared fidelity
of their target states.

This removes the auxiliary large-reference side condition by padding the
reference register with a right-summand embedding before applying the large
reference version. -/
theorem overlapSq_le_squaredFidelity_of_purifies
    {Ψ Φ : PureVector (Prod r a)} {ρ σ : State a}
    (hΨ : Ψ.Purifies ρ) (hΦ : Φ.Purifies σ) :
    Ψ.overlapSq Φ ≤ ρ.squaredFidelity σ := by
  classical
  let V := ReferenceIsometry.sumInr a r
  have hΨ' : (V.applyPureVector Ψ).Purifies ρ := V.applyPureVector_purifies hΨ
  have hΦ' : (V.applyPureVector Φ).Purifies σ := V.applyPureVector_purifies hΦ
  have hcard : Fintype.card a ≤ Fintype.card (Sum a r) := by
    simp [Fintype.card_sum]
  have hbound :=
    overlapSq_le_squaredFidelity_of_purifies_of_card_le hΨ' hΦ' hcard
  rwa [V.overlapSq_applyPureVector Ψ Φ] at hbound











end PureVector

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]

/-- A right-reference-side isometry preserves squared pure-vector overlaps. -/
theorem overlapSq_applyPureVectorRight (V : ReferenceIsometry r₁ r₂)
    (Ψ Φ : PureVector (Prod a r₁)) :
    (V.applyPureVectorRight Ψ).overlapSq (V.applyPureVectorRight Φ) =
      Ψ.overlapSq Φ := by
  rw [ReferenceIsometry.applyPureVectorRight, ReferenceIsometry.applyPureVectorRight]
  rw [PureVector.overlapSq_reindex]
  rw [V.overlapSq_applyPureVector]
  rw [PureVector.overlapSq_reindex]

end ReferenceIsometry

namespace State

variable {r : Type v}
variable [Fintype r] [DecidableEq r]
variable {a : Type u}
variable [Fintype a] [DecidableEq a]



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]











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

theorem solution
    (Φ : Channel a b) (ρ σ : State a) :
    ρ.squaredFidelity σ ≤
      (Φ.applyState ρ).squaredFidelity (Φ.applyState σ) := by
  classical
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  have hTPK : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  let V := MatrixMap.krausStinespringIsometry K hTPK
  obtain ⟨U, hUeq, _hUle⟩ :=
    State.exists_referenceUnitary_canonicalPurification_overlapSq_eq_squaredFidelity ρ σ
  let Ψ : PureVector (Prod a a) := ρ.canonicalPurification
  let Θ : PureVector (Prod a a) := U.applyPureVector σ.canonicalPurification
  let Ψout : PureVector (Prod a (Prod b (a × b))) := V.applyPureVectorRight Ψ
  let Θout : PureVector (Prod a (Prod b (a × b))) := V.applyPureVectorRight Θ
  let τρ : State (Prod b (a × b)) := Ψout.state.marginalB
  let τσ : State (Prod b (a × b)) := Θout.state.marginalB
  have hΨpur : Ψ.Purifies ρ := by
    simpa [Ψ] using ρ.canonicalPurification_purifies
  have hΘpur : Θ.Purifies σ := by
    simpa [Θ] using
      U.toReferenceIsometry.applyPureVector_purifies σ.canonicalPurification_purifies
  have hΨoutpur : Ψout.Purifies τρ := by
    simp [Ψout, τρ]
  have hΘoutpur : Θout.Purifies τσ := by
    simp [Θout, τσ]
  have hoverlap_bound : Ψout.overlapSq Θout ≤ τρ.squaredFidelity τσ :=
    PureVector.overlapSq_le_squaredFidelity_of_purifies hΨoutpur hΘoutpur
  have hoverlap_pres : Ψout.overlapSq Θout = Ψ.overlapSq Θ := by
    simpa [Ψout, Θout, V] using V.overlapSq_applyPureVectorRight Ψ Θ
  haveI : Nonempty (a × b) :=
    ⟨(Classical.choice ρ.nonempty, Classical.choice (Φ.applyState ρ).nonempty)⟩
  have htrace_env : τρ.squaredFidelity τσ ≤
      τρ.marginalA.squaredFidelity τσ.marginalA :=
    State.squaredFidelity_le_marginalA_squaredFidelity τρ τσ
  have hτρm : τρ.marginalA = Φ.applyState ρ := by
    apply State.ext
    calc
      τρ.marginalA.matrix = MatrixMap.ofKraus K ρ.matrix := by
        simpa [τρ, Ψout, V] using
          MatrixMap.marginalA_marginalB_applyPureVectorRight_krausStinespringIsometry
            K hTPK hΨpur
      _ = (Φ.applyState ρ).matrix := by
        simp [Channel.applyState, hK]
  have hτσm : τσ.marginalA = Φ.applyState σ := by
    apply State.ext
    calc
      τσ.marginalA.matrix = MatrixMap.ofKraus K σ.matrix := by
        simpa [τσ, Θout, V] using
          MatrixMap.marginalA_marginalB_applyPureVectorRight_krausStinespringIsometry
            K hTPK hΘpur
      _ = (Φ.applyState σ).matrix := by
        simp [Channel.applyState, hK]
  calc
    ρ.squaredFidelity σ = Ψ.overlapSq Θ := by
      simpa [Ψ, Θ] using hUeq
    _ = Ψout.overlapSq Θout := hoverlap_pres.symm
    _ ≤ τρ.squaredFidelity τσ := hoverlap_bound
    _ ≤ τρ.marginalA.squaredFidelity τσ.marginalA := htrace_env
    _ = (Φ.applyState ρ).squaredFidelity (Φ.applyState σ) := by
      rw [hτρm, hτσm]
