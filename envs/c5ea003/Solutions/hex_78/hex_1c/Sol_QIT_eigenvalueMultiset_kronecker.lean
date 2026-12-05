-- Prove2me | solution 1 for QIT.eigenvalueMultiset_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:37:32.693067+00:00
-- url     : https://prove2.me/submissions/82a2aaef-6011-44bc-bd9b-7a9b150479e0

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_ad.hex_d9.Thm_QIT_eigenvalueMultiset_diagonal_ofReal

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/



















/-!
# Kronecker spectrum of tensor-power states

For a density state `ρ`, the eigenvalues of the IID tensor power `ρ.tensorPower n`
are exactly the `n`-fold products of the eigenvalues of `ρ`: the eigenvalue
multiset of `ρ^{⊗ n}` is the `n`-fold pairwise-product multiset of the
eigenvalue multiset of `ρ`. This is the spectral-input keystone for the
additivity of von Neumann entropy under tensor powers
[Wilde2011Qst, qit-notes.tex:1888-1920] and for the typical-subspace
analysis of the HSW classical-capacity theorem.

The proof transports the hermitian spectral theorem across the Kronecker
product: if `A = Uₐ · diag(α) · Uₐ†` and `B = U_B · diag(β) · U_B†`, then
`A ⊗ B = (Uₐ ⊗ U_B) · diag(α · β) · (Uₐ ⊗ U_B)†`, and `Uₐ ⊗ U_B` is unitary;
characteristic polynomials (hence eigenvalue multisets) are invariant under
unitary similarity.
-/


open scoped ComplexOrder MatrixOrder

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## Eigenvalue multisets of Hermitian matrices -/













/-- Characteristic polynomial of a unitary conjugate equals that of the
original matrix (similarity invariance of the characteristic polynomial). -/
lemma charpoly_conjStarAlgAut (M : CMatrix a) (u : Matrix.unitaryGroup a ℂ) :
    (Unitary.conjStarAlgAut ℂ _ u M).charpoly = M.charpoly := by
  rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]





/-! ## Spectra of finite block-diagonal Hermitian matrices -/











/-! ## The tensor-power spectrum -/

namespace State



end State

/-! ## Von Neumann entropy additivity under tensor powers

For a density state `ρ`, `S(ρ^{⊗ n}) = n · S(ρ)`. The proof rewrites the
entropy (a sum over the eigenvalue multiset) via the Kronecker-spectrum
theorem above, then expands `xlog2(∏ λⱼ)` using `log(∏ λⱼ) = Σⱼ log λⱼ`
(with the `0 log 0 := 0` convention absorbing the zero-eigenvalue case);
each single-system eigenvalue then appears in `|spec(ρ)|^{n-1}` tuples and
the trace-1 normalization `Σ λ = 1` collapses the cross-terms, leaving
`n · S(ρ)` [Wilde2011Qst, qit-notes.tex:1888-1920]. -/







namespace State

/-! ### Bridges between `vonNeumann` and the eigenvalue multiset -/









/-! ### `xlog2` of a product of nonneg reals

Multiplying by `Real.log 2 ≠ 0` eliminates the `if x = 0` branch in `xlog2`
and lets us use `Real.log_mul`, the cleanest way to split `xlog2 (x * y)`.
The `0 log 0 := 0` convention holds because `Real.log 0 = 0` and so
`0 * log 0 = 0`, removing the need for case analysis on zero eigenvalues. -/





/-! ### The Kronecker-pair multiset-sum identity (single recursion step) -/









/-! ### Entropy of classical-quantum states -/









/-! ### Product-state entropy -/



/-! ### The tensor-power entropy-sum identity, by induction on `n` -/







/-! ### Main theorem: von Neumann entropy is additive under tensor powers -/



end State







end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/



















/-!
# Kronecker spectrum of tensor-power states

For a density state `ρ`, the eigenvalues of the IID tensor power `ρ.tensorPower n`
are exactly the `n`-fold products of the eigenvalues of `ρ`: the eigenvalue
multiset of `ρ^{⊗ n}` is the `n`-fold pairwise-product multiset of the
eigenvalue multiset of `ρ`. This is the spectral-input keystone for the
additivity of von Neumann entropy under tensor powers
[Wilde2011Qst, qit-notes.tex:1888-1920] and for the typical-subspace
analysis of the HSW classical-capacity theorem.

The proof transports the hermitian spectral theorem across the Kronecker
product: if `A = Uₐ · diag(α) · Uₐ†` and `B = U_B · diag(β) · U_B†`, then
`A ⊗ B = (Uₐ ⊗ U_B) · diag(α · β) · (Uₐ ⊗ U_B)†`, and `Uₐ ⊗ U_B` is unitary;
characteristic polynomials (hence eigenvalue multisets) are invariant under
unitary similarity.
-/



open scoped ComplexOrder MatrixOrder

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## Eigenvalue multisets of Hermitian matrices -/

theorem solution (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    eigenvalueMultiset (kronecker_isHermitian A B hA hB) =
      (eigenvalueMultiset hA).bind fun α =>
        (eigenvalueMultiset hB).map fun β => α * β := by
  -- Diagonalize both factors spectrally.
  let UA : Matrix.unitaryGroup a ℂ := hA.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ := hB.eigenvectorUnitary
  let U : Matrix.unitaryGroup (Prod a b) ℂ :=
    ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
      Matrix.kronecker_mem_unitary UA.2 UB.2⟩
  let α : a → ℝ := hA.eigenvalues
  let β : b → ℝ := hB.eigenvalues
  let dprod : Prod a b → ℝ := fun i => α i.1 * β i.2
  have hA_spec : A = Unitary.conjStarAlgAut ℂ _ UA
      (Matrix.diagonal fun i => (α i : ℂ)) := by
    simpa [UA, α, Function.comp_def] using hA.spectral_theorem
  have hB_spec : B = Unitary.conjStarAlgAut ℂ _ UB
      (Matrix.diagonal fun i => (β i : ℂ)) := by
    simpa [UB, β, Function.comp_def] using hB.spectral_theorem
  -- `A ⊗ B = (Uₐ ⊗ U_B) · diag(α·β) · (Uₐ ⊗ U_B)†`.
  have hAB_spec : Matrix.kronecker A B = Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal fun i => (dprod i : ℂ)) := by
    rw [hA_spec, hB_spec]
    simp only [Unitary.conjStarAlgAut_apply, dprod, star_eq_conjTranspose,
      U, Matrix.kronecker, ← Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
      Complex.ofReal_mul]
  have hDprod_self : IsSelfAdjoint fun i : Prod a b => (dprod i : ℂ) := by
    show star ((fun i : Prod a b => (dprod i : ℂ))) = (fun i => (dprod i : ℂ))
    funext i
    show (starRingEnd ℂ) ((dprod i : ℝ) : ℂ) = ((dprod i : ℝ) : ℂ)
    exact Complex.conj_ofReal _
  have hDiagDprod : (Matrix.diagonal fun i => (dprod i : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ hDprod_self
  -- Characteristic polynomials agree by similarity invariance.
  have hCharpoly :
      (Matrix.kronecker A B).charpoly =
        (Matrix.diagonal fun i => (dprod i : ℂ)).charpoly := by
    rw [hAB_spec, charpoly_conjStarAlgAut]
  -- Equal characteristic polynomials give equal eigenvalue functions.
  have hEigEq :
      (kronecker_isHermitian A B hA hB).eigenvalues =
        hDiagDprod.eigenvalues :=
    (kronecker_isHermitian A B hA hB).eigenvalues_eq_eigenvalues_iff hDiagDprod
      |>.mpr hCharpoly
  -- Reduce to the diagonal spectrum and unfold the bind form.
  show Multiset.map (kronecker_isHermitian A B hA hB).eigenvalues
        Finset.univ.val = _
  rw [hEigEq]
  -- Fold LHS into the `eigenvalueMultiset` form so the diagonal lemma applies.
  show eigenvalueMultiset hDiagDprod =
      (eigenvalueMultiset hA).bind fun α_ =>
        (eigenvalueMultiset hB).map fun β_ => α_ * β_
  rw [eigenvalueMultiset_diagonal_ofReal dprod hDiagDprod]
  -- Convert `map dprod univ_{a×b}` to the bind over the factor multisets.
  show Multiset.map dprod (Finset.univ : Finset (Prod a b)).val =
      (Multiset.map hA.eigenvalues (Finset.univ : Finset a).val).bind
        fun α_ => (Multiset.map hB.eigenvalues (Finset.univ : Finset b).val).map
          fun β_ => α_ * β_
  rw [← Finset.univ_product_univ, Finset.product_val]
  -- Unfold `s ×ˢ t = s.bind fun a => t.map (Prod.mk a)` (definition of
  -- `Multiset.product`) and push the maps through the binds until both sides
  -- are binds over the factor index multisets.
  show Multiset.map (fun p => α p.1 * β p.2)
        ((Finset.univ : Finset a).val.bind
          fun x => (Finset.univ : Finset b).val.map fun y => (x, y)) = _
  simp only [Multiset.map_bind, Multiset.map_map, Function.comp_def,
    Multiset.bind_map]
  -- Both sides now reduce to `univ_a.val.bind (fun a => map (α a * β ·) univ_b.val)`,
  -- since `α = hA.eigenvalues` and `β = hB.eigenvalues` by definition.
  rfl
