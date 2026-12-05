-- Prove2me | solution 1 for QIT.PureVector.overlapSq_le_squaredFidelity_of_purifies_of_card_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:45:41.584243+00:00
-- url     : https://prove2.me/submissions/124c6d1e-76af-4842-9d59-f9011c809c9a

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
import Theorems.hex_60.hex_f2.Thm_QIT_MatrixMap_posSemidef_one_sub_of_posSemidef_idempotent
import Theorems.hex_e7.hex_2c.Thm_QIT_PureVector_exists_referenceIsometry_amplitudeMatrix_eq_sqrtMatrix_mul_transpose
import Theorems.hex_4c.hex_98.Thm_QIT_traceNorm_variational_contraction_abs_trace_le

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

/-- Entrywise orthonormal-column form of `Vᴴ * V = 1`. -/
theorem sum_mul_star (i j : r₁) :
    (Finset.univ.sum fun k : r₂ => V.matrix k i * star (V.matrix k j)) =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun V.isometry j) i
  simpa [Matrix.mul_apply, Matrix.conjTranspose, Matrix.one_apply, eq_comm, mul_comm] using h



variable {r₃ : Type w} [Fintype r₃] [DecidableEq r₃]

















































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







end State

namespace PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

theorem overlap_eq_trace_conjTranspose_amplitudeMatrix_mul
    (Ψ Φ : PureVector (Prod r a)) :
    Ψ.overlap Φ = (Matrix.conjTranspose Ψ.amplitudeMatrix * Φ.amplitudeMatrix).trace := by
  classical
  simp [PureVector.overlap, PureVector.amplitudeMatrix, Matrix.trace, Matrix.mul_apply,
    Matrix.conjTranspose, mul_comm]
  conv_lhs =>
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]

















private theorem referenceIsometry_transpose_mul_conjTranspose
    (V : ReferenceIsometry a r) :
    Matrix.transpose V.matrix * Matrix.conjTranspose (Matrix.transpose V.matrix) =
      (1 : CMatrix a) := by
  ext i j
  have h := V.sum_mul_star i j
  simpa [Matrix.mul_apply, Matrix.transpose, Matrix.conjTranspose, Matrix.one_apply,
    eq_comm, mul_comm] using h

private theorem referenceIsometry_transpose_cross_contraction
    (V W : ReferenceIsometry a r) :
    Matrix.conjTranspose
        (Matrix.transpose W.matrix * Matrix.conjTranspose (Matrix.transpose V.matrix)) *
        (Matrix.transpose W.matrix * Matrix.conjTranspose (Matrix.transpose V.matrix))
      ≤ (1 : CMatrix a) := by
  classical
  let TV : Matrix a r ℂ := Matrix.transpose V.matrix
  let TW : Matrix a r ℂ := Matrix.transpose W.matrix
  have hTV : TV * Matrix.conjTranspose TV = (1 : CMatrix a) := by
    simpa [TV] using referenceIsometry_transpose_mul_conjTranspose V
  have hTW : TW * Matrix.conjTranspose TW = (1 : CMatrix a) := by
    simpa [TW] using referenceIsometry_transpose_mul_conjTranspose W
  have hproj_le : Matrix.conjTranspose TW * TW ≤ (1 : CMatrix r) := by
    have hP : (Matrix.conjTranspose TW * TW).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self TW
    have hdiff_pos : ((1 : CMatrix r) - Matrix.conjTranspose TW * TW).PosSemidef := by
      have hidem :
          (Matrix.conjTranspose TW * TW) * (Matrix.conjTranspose TW * TW) =
            Matrix.conjTranspose TW * TW := by
        calc
          (Matrix.conjTranspose TW * TW) * (Matrix.conjTranspose TW * TW) =
              Matrix.conjTranspose TW * (TW * Matrix.conjTranspose TW) * TW := by
            simp [Matrix.mul_assoc]
          _ = Matrix.conjTranspose TW * (1 : CMatrix a) * TW := by
            rw [hTW]
          _ = Matrix.conjTranspose TW * TW := by
            simp
      exact MatrixMap.posSemidef_one_sub_of_posSemidef_idempotent
        (Matrix.conjTranspose TW * TW) hP hidem
    exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hdiff_pos)
  have hconj :
      TV * (Matrix.conjTranspose TW * TW) * Matrix.conjTranspose TV ≤
        TV * (1 : CMatrix r) * Matrix.conjTranspose TV := by
    have hnon : 0 ≤ (1 : CMatrix r) - Matrix.conjTranspose TW * TW :=
      sub_nonneg.mpr hproj_le
    have hpos :
        0 ≤ TV * ((1 : CMatrix r) - Matrix.conjTranspose TW * TW) *
            Matrix.conjTranspose TV := by
      have h :=
        (Matrix.nonneg_iff_posSemidef.mp hnon).conjTranspose_mul_mul_same
          (Matrix.conjTranspose TV)
      simpa [Matrix.conjTranspose_conjTranspose] using
        (Matrix.nonneg_iff_posSemidef.mpr h)
    have hdiff :
        TV * ((1 : CMatrix r) - Matrix.conjTranspose TW * TW) *
            Matrix.conjTranspose TV =
          TV * (1 : CMatrix r) * Matrix.conjTranspose TV -
            TV * (Matrix.conjTranspose TW * TW) * Matrix.conjTranspose TV := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    exact sub_nonneg.mp (by simpa [hdiff] using hpos)
  have hK :
      Matrix.conjTranspose (TW * Matrix.conjTranspose TV) *
          (TW * Matrix.conjTranspose TV) =
        TV * (Matrix.conjTranspose TW * TW) * Matrix.conjTranspose TV := by
    simp [TV, TW, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hK]
  calc
    TV * (Matrix.conjTranspose TW * TW) * Matrix.conjTranspose TV ≤
        TV * (1 : CMatrix r) * Matrix.conjTranspose TV := hconj
    _ = 1 := by
      simp [hTV]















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

open QIT
open QIT.PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

theorem solution
    {Ψ Φ : PureVector (Prod r a)} {ρ σ : State a}
    (hΨ : Ψ.Purifies ρ) (hΦ : Φ.Purifies σ)
    (hcard : Fintype.card a ≤ Fintype.card r) :
    Ψ.overlapSq Φ ≤ ρ.squaredFidelity σ := by
  classical
  obtain ⟨V, hV⟩ :=
    exists_referenceIsometry_amplitudeMatrix_eq_sqrtMatrix_mul_transpose hΨ hcard
  obtain ⟨W, hW⟩ :=
    exists_referenceIsometry_amplitudeMatrix_eq_sqrtMatrix_mul_transpose hΦ hcard
  let K : CMatrix a :=
    Matrix.transpose W.matrix * Matrix.conjTranspose (Matrix.transpose V.matrix)
  have hK : Matrix.conjTranspose K * K ≤ (1 : CMatrix a) := by
    simpa [K] using referenceIsometry_transpose_cross_contraction V W
  have hoverlap :
      Ψ.overlap Φ = ((ρ.sqrtMatrix * σ.sqrtMatrix) * K).trace := by
    calc
      Ψ.overlap Φ =
          (Matrix.conjTranspose Ψ.amplitudeMatrix * Φ.amplitudeMatrix).trace := by
        rw [overlap_eq_trace_conjTranspose_amplitudeMatrix_mul]
      _ =
          (Matrix.conjTranspose (ρ.sqrtMatrix * Matrix.transpose V.matrix) *
              (σ.sqrtMatrix * Matrix.transpose W.matrix)).trace := by
        rw [hV, hW]
      _ =
          (Matrix.conjTranspose (Matrix.transpose V.matrix) *
              (ρ.sqrtMatrix * σ.sqrtMatrix) * Matrix.transpose W.matrix).trace := by
        simp [Matrix.conjTranspose_mul, ρ.sqrtMatrix_isHermitian.eq,
          Matrix.mul_assoc]
      _ =
          ((ρ.sqrtMatrix * σ.sqrtMatrix) * Matrix.transpose W.matrix *
              Matrix.conjTranspose (Matrix.transpose V.matrix)).trace := by
        calc
          (Matrix.conjTranspose (Matrix.transpose V.matrix) *
              (ρ.sqrtMatrix * σ.sqrtMatrix) * Matrix.transpose W.matrix).trace =
              (Matrix.conjTranspose (Matrix.transpose V.matrix) *
                ((ρ.sqrtMatrix * σ.sqrtMatrix) * Matrix.transpose W.matrix)).trace := by
            simp [Matrix.mul_assoc]
          _ =
              (((ρ.sqrtMatrix * σ.sqrtMatrix) * Matrix.transpose W.matrix) *
                Matrix.conjTranspose (Matrix.transpose V.matrix)).trace := by
            exact Matrix.trace_mul_comm _ _
          _ =
              ((ρ.sqrtMatrix * σ.sqrtMatrix) * Matrix.transpose W.matrix *
                Matrix.conjTranspose (Matrix.transpose V.matrix)).trace := by
            simp [Matrix.mul_assoc]
      _ = ((ρ.sqrtMatrix * σ.sqrtMatrix) * K).trace := by
        simp [K, Matrix.mul_assoc]
  have habs :
      Complex.abs (Ψ.overlap Φ) ≤ traceNorm (ρ.sqrtMatrix * σ.sqrtMatrix) := by
    rw [hoverlap]
    exact traceNorm_variational_contraction_abs_trace_le
      (ρ.sqrtMatrix * σ.sqrtMatrix) K hK
  rw [PureVector.overlapSq_eq_normSq,
    State.squaredFidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix_sq]
  exact complex_normSq_le_sq_of_abs_le habs
