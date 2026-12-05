-- Prove2me | solution 1 for QIT.State.squaredFidelity_le_marginalA_squaredFidelity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:47:42.653259+00:00
-- url     : https://prove2.me/submissions/ac8e03ec-b130-4782-ab80-06671f6ca0c5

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
import Theorems.hex_4a.hex_ff.Thm_QIT_traceNorm_variational_exists_unitary_abs_trace
import Theorems.hex_96.hex_16.Thm_QIT_traceNorm_variational_unitary_abs_trace_le

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Pure vectors and rank-one states

Rank-one vector kernels provide pure-state infrastructure for the purification
route registered from [Wilde2011Qst, qit-notes.tex:10238-10290] and
[Gour2024Resources, BookQRT.tex:2051-2069].
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v

noncomputable section

variable {a : Type u}









variable [Fintype a]







variable [DecidableEq a]



namespace PureVector

variable (ψ : PureVector a)

















/-- Relabeling a pure vector and then forming its state agrees with relabeling
the associated rank-one state. -/
theorem reindex_state {β : Type v} [Fintype β] [DecidableEq β]
    (e : a ≃ β) :
    (ψ.reindex e).state = ψ.state.reindex e := by
  apply State.ext
  ext i j
  simp [State.reindex, PureVector.state, rankOneMatrix_apply]

variable {b : Type v} [Fintype b] [DecidableEq b]

















end PureVector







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





end ReferenceIsometry

namespace MatrixMap

variable {κ : Type w}
variable [Fintype κ] [DecidableEq κ]
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]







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







/-- Reassociating a purification of `ρAB` as `(reference × B) × A`
purifies the `A` marginal. -/
theorem reindex_marginalAReferenceEquiv_purifies_marginalA
    {b : Type w} [Fintype b] [DecidableEq b]
    {Ψ : PureVector (Prod r (Prod a b))} {ρ : State (Prod a b)}
    (hΨ : Ψ.Purifies ρ) :
    (Ψ.reindex (marginalAReferenceEquiv r a b)).Purifies ρ.marginalA := by
  rw [PureVector.purifies_iff]
  rw [State.marginalA_matrix, ← hΨ]
  ext x y
  simp [PureVector.reindex_state, State.reindex, partialTraceA,
    partialTraceB, PureVector.state_matrix, rankOneMatrix_apply, marginalAReferenceEquiv]
  rw [Fintype.sum_prod_type, Finset.sum_comm]























end PureVector

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]



end ReferenceIsometry

namespace State

variable {r : Type v}
variable [Fintype r] [DecidableEq r]
variable {a : Type u}
variable [Fintype a] [DecidableEq a]



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [DecidableEq a] [DecidableEq b] in
private theorem card_le_prod_prod_right [Nonempty b] :
    Fintype.card a ≤ Fintype.card (Prod (Prod a b) b) := by
  have hbpos : 0 < Fintype.card b := Fintype.card_pos_iff.mpr inferInstance
  have h1 : Fintype.card a ≤ Fintype.card a * Fintype.card b :=
    Nat.le_mul_of_pos_right (Fintype.card a) hbpos
  have h2 : Fintype.card a * Fintype.card b ≤
      (Fintype.card a * Fintype.card b) * Fintype.card b :=
    Nat.le_mul_of_pos_right (Fintype.card a * Fintype.card b) hbpos
  simpa [Fintype.card_prod, Nat.mul_assoc] using h1.trans h2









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

theorem solution [Nonempty b]
    (ρ σ : State (Prod a b)) :
    ρ.squaredFidelity σ ≤ ρ.marginalA.squaredFidelity σ.marginalA := by
  classical
  obtain ⟨U, hUeq, _hUle⟩ :=
    State.exists_referenceUnitary_canonicalPurification_overlapSq_eq_squaredFidelity ρ σ
  let Ψ : PureVector (Prod (Prod a b) (Prod a b)) := ρ.canonicalPurification
  let Φ : PureVector (Prod (Prod a b) (Prod a b)) :=
    U.applyPureVector σ.canonicalPurification
  let e := PureVector.marginalAReferenceEquiv (Prod a b) a b
  have hΨ : Ψ.Purifies ρ := by
    simpa [Ψ] using ρ.canonicalPurification_purifies
  have hΦ : Φ.Purifies σ := by
    simpa [Φ] using
      U.toReferenceIsometry.applyPureVector_purifies σ.canonicalPurification_purifies
  have hΨA : (Ψ.reindex e).Purifies ρ.marginalA := by
    simpa [e] using
      PureVector.reindex_marginalAReferenceEquiv_purifies_marginalA hΨ
  have hΦA : (Φ.reindex e).Purifies σ.marginalA := by
    simpa [e] using
      PureVector.reindex_marginalAReferenceEquiv_purifies_marginalA hΦ
  have hcard : Fintype.card a ≤ Fintype.card (Prod (Prod a b) b) := by
    simpa using card_le_prod_prod_right (a := a) (b := b)
  have hbound :=
    PureVector.overlapSq_le_squaredFidelity_of_purifies_of_card_le
      hΨA hΦA hcard
  rw [PureVector.overlapSq_reindex] at hbound
  rw [← hUeq] at hbound
  simpa [Ψ, Φ] using hbound
