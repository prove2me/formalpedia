-- Prove2me | solution 1 for QIT.State.pureVector_marginalA_vonNeumann_eq_marginalB
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:18.413911+00:00
-- url     : https://prove2.me/submissions/a017eaee-3ab8-49b7-b09c-f6095569a523

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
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
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Amplitude Gram matrices for purifications

This module exposes the target-side matrix view used by the purification
equivalence route registered from [Wilde2011Qst, qit-notes.tex:10320-10338]
and [Gour2024Resources, BookQRT.tex:2051-2069].  For a pure vector on
`Prod r a`, the reference system is the first factor.  The amplitude matrix
therefore has target rows and reference columns, so tracing out the reference
factor yields `A * Aᴴ`.
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v w

noncomputable section

namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]





/-- Tracing out the reference factor of a rank-one pure state gives the
target-side amplitude Gram matrix. -/
theorem partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose
    (Ψ : PureVector (Prod r a)) :
    partialTraceA (a := r) (b := a) (rankOneMatrix Ψ.amp) =
      Ψ.amplitudeMatrix * Matrix.conjTranspose Ψ.amplitudeMatrix := by
  ext x y
  simp [partialTraceA, rankOneMatrix_apply, amplitudeMatrix, Matrix.mul_apply]





end PureVector

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/















/-!
# Quantum entropy

Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
entropy, and conditional mutual information. The trace norm is defined in
`QIT.States.TraceNorm.Distance`. Entropy is defined via the
eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
boundary. Relative entropy is exposed in bits, matching the base-2 entropy
convention used by conditional entropy and conditional mutual information.
The source definitions are registered from [Tomamichel2015FiniteResources,
renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
[SutterFawziRenner2015Recovery, universalRecMap.tex:166-169].
-/

section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]











/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport



namespace State



/-- The von Neumann entropy, rewritten as a multiset sum over the
eigenvalue multiset: `S(ρ) = -∑_{λ ∈ spec(ρ)} xlog2 λ`. -/
lemma vonNeumann_eq_neg_sum_eigenvalueMultiset (ρ : State a) :
    vonNeumann ρ = -((eigenvalueMultiset ρ.pos.isHermitian).map xlog2).sum := by
  show -(Finset.univ.sum fun i => xlog2 (ρ.pos.isHermitian.eigenvalues i)) = _
  rw [eigenvalueMultiset, Finset.sum_eq_multiset_sum, Multiset.map_map]
  rfl



































variable {b : Type v} [Fintype b] [DecidableEq b]







variable {c : Type w} [Fintype c] [DecidableEq c]





private theorem roots_X_pow_map_re_xlog2_sum_zero (n : ℕ) :
    ((Polynomial.X ^ n : Polynomial ℂ).roots.map fun z : ℂ => xlog2 z.re).sum = 0 := by
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton]
  simp [xlog2]

private theorem roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    {P Q : Polynomial ℂ} (m n : ℕ) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Polynomial.X ^ m * P = Polynomial.X ^ n * Q) :
    (P.roots.map fun z : ℂ => xlog2 z.re).sum =
      (Q.roots.map fun z : ℂ => xlog2 z.re).sum := by
  have hXm : (Polynomial.X ^ m : Polynomial ℂ) ≠ 0 := by simp
  have hXn : (Polynomial.X ^ n : Polynomial ℂ) ≠ 0 := by simp
  have hleft_ne : (Polynomial.X ^ m : Polynomial ℂ) * P ≠ 0 := mul_ne_zero hXm hP
  have hright_ne : (Polynomial.X ^ n : Polynomial ℂ) * Q ≠ 0 := mul_ne_zero hXn hQ
  have hroots := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul hleft_ne, Polynomial.roots_mul hright_ne] at hroots
  have hsum :=
    congrArg (fun s : Multiset ℂ => (s.map fun z : ℂ => xlog2 z.re).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add] at hsum
  rw [roots_X_pow_map_re_xlog2_sum_zero m,
    roots_X_pow_map_re_xlog2_sum_zero n] at hsum
  simpa using hsum

private theorem pureVector_marginalA_matrix_eq_conjTranspose_mul_amplitudeMatrix
    {r : Type u} {α : Type v} [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (Ψ : PureVector (Prod r α)) :
    Ψ.state.marginalA.matrix =
      Matrix.transpose Ψ.amplitudeMatrix *
        Matrix.conjTranspose (Matrix.transpose Ψ.amplitudeMatrix) := by
  ext i j
  simp [PureVector.amplitudeMatrix, State.marginalA, QIT.partialTraceB,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    PureVector.state_matrix, rankOneMatrix_apply]





end State



namespace State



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
# Quantum entropy

Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
entropy, and conditional mutual information. The trace norm is defined in
`QIT.States.TraceNorm.Distance`. Entropy is defined via the
eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
boundary. Relative entropy is exposed in bits, matching the base-2 entropy
convention used by conditional entropy and conditional mutual information.
The source definitions are registered from [Tomamichel2015FiniteResources,
renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
[SutterFawziRenner2015Recovery, universalRecMap.tex:166-169].
-/



open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

open QIT

universe u v w



variable {a : Type u} [Fintype a] [DecidableEq a]











/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport



open QIT
open QIT.State







































variable {b : Type v} [Fintype b] [DecidableEq b]







variable {c : Type w} [Fintype c] [DecidableEq c]

theorem solution
    {r : Type u} {α : Type v} [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (Ψ : PureVector (Prod r α)) :
    Ψ.state.marginalA.vonNeumann = Ψ.state.marginalB.vonNeumann := by
  let A : Matrix α r ℂ := Ψ.amplitudeMatrix
  let AT : Matrix r α ℂ := Matrix.transpose A
  have hA :
      Ψ.state.marginalA.matrix = AT * Matrix.conjTranspose AT := by
    simpa [A, AT] using pureVector_marginalA_matrix_eq_conjTranspose_mul_amplitudeMatrix Ψ
  have hB :
      Ψ.state.marginalB.matrix = A * Matrix.conjTranspose A := by
    rw [State.marginalB_matrix, PureVector.state_matrix]
    simpa [A] using
      PureVector.partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose Ψ
  have hright_matrix :
      Matrix.conjTranspose AT * AT =
        Matrix.transpose (A * Matrix.conjTranspose A) := by
    ext i j
    simp [A, AT, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      mul_comm]
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset,
    vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  have hchar :
      Polynomial.X ^ Fintype.card α * Ψ.state.marginalA.matrix.charpoly =
        Polynomial.X ^ Fintype.card r * Ψ.state.marginalB.matrix.charpoly := by
    rw [hA, hB]
    have hcomm :=
      Matrix.charpoly_mul_comm' (A := AT) (B := Matrix.conjTranspose AT)
    rw [hright_matrix, Matrix.charpoly_transpose] at hcomm
    simpa [A, AT, Matrix.mul_assoc] using hcomm
  have hP : Ψ.state.marginalA.matrix.charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hQ : Ψ.state.marginalB.matrix.charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hroot :=
    roots_re_xlog2_sum_eq_of_X_pow_mul_eq
      (P := Ψ.state.marginalA.matrix.charpoly)
      (Q := Ψ.state.marginalB.matrix.charpoly)
      (Fintype.card α) (Fintype.card r) hP hQ hchar
  have hrootsA := Ψ.state.marginalA.pos.isHermitian.roots_charpoly_eq_eigenvalues
  have hrootsB := Ψ.state.marginalB.pos.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hrootsA, hrootsB] at hroot
  simpa [eigenvalueMultiset, Multiset.map_map, Function.comp_def] using hroot
