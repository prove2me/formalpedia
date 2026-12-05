-- Prove2me | Definitions.hex_01.hex_31.Def_QIT_Information_Entropy_EntropyTensorPower
-- name    : QIT_Information_Entropy_EntropyTensorPower
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:04:13.457866+00:00
-- url     : https://prove2.me/theorems/0131a4b3-355b-5847-a02d-950e3f50a46a
-- title:
--   Kronecker spectrum of tensor-power states
-- statement:
--   For a density state `ρ`, the eigenvalues of the IID tensor power `ρ.tensorPower n`
--   are exactly the `n`-fold products of the eigenvalues of `ρ`: the eigenvalue
--   multiset of `ρ^{⊗ n}` is the `n`-fold pairwise-product multiset of the
--   eigenvalue multiset of `ρ`. This is the spectral-input keystone for the
--   additivity of von Neumann entropy under tensor powers
--   [Wilde2011Qst, qit-notes.tex:1888-1920] and for the typical-subspace
--   analysis of the HSW classical-capacity theorem.
--
--   The proof transports the hermitian spectral theorem across the Kronecker
--   product: if `A = Uₐ · diag(α) · Uₐ†` and `B = U_B · diag(β) · U_B†`, then
--   `A ⊗ B = (Uₐ ⊗ U_B) · diag(α · β) · (Uₐ ⊗ U_B)†`, and `Uₐ ⊗ U_B` is unitary;
--   characteristic polynomials (hence eigenvalue multisets) are invariant under
--   unitary similarity. ## Eigenvalue multisets of Hermitian matrices ## Spectra of finite block-diagonal Hermitian matrices ## The tensor-power spectrum ## Von Neumann entropy additivity under tensor powers
--
--   For a density state `ρ`, `S(ρ^{⊗ n}) = n · S(ρ)`. The proof rewrites the
--   entropy (a sum over the eigenvalue multiset) via the Kronecker-spectrum
--   theorem above, then expands `xlog2(∏ λⱼ)` using `log(∏ λⱼ) = Σⱼ log λⱼ`
--   (with the `0 log 0 := 0` convention absorbing the zero-eigenvalue case);
--   each single-system eigenvalue then appears in `|spec(ρ)|^{n-1}` tuples and
--   the trace-1 normalization `Σ λ = 1` collapses the cross-terms, leaving
--   `n · S(ρ)` [Wilde2011Qst, qit-notes.tex:1888-1920]. ### Bridges between `vonNeumann` and the eigenvalue multiset ### `xlog2` of a product of nonneg reals
--
--   Multiplying by `Real.log 2 ≠ 0` eliminates the `if x = 0` branch in `xlog2`
--   and lets us use `Real.log_mul`, the cleanest way to split `xlog2 (x * y)`.
--   The `0 log 0 := 0` convention holds because `Real.log 0 = 0` and so
--   `0 * log 0 = 0`, removing the need for case analysis on zero eigenvalues. ### The Kronecker-pair multiset-sum identity (single recursion step) ### Entropy of classical-quantum states ### Product-state entropy ### The tensor-power entropy-sum identity, by induction on `n` ### Main theorem: von Neumann entropy is additive under tensor powers
--
--   The Kronecker product of two Hermitian matrices is Hermitian. The `n`-fold pairwise-product multiset `s^{⊗ n}`: each element is a product of `n` elements drawn from `s`. A block-diagonal matrix with Hermitian blocks is Hermitian.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/EntropyTensorPower.lean

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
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





omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- The Kronecker product of two Hermitian matrices is Hermitian. -/
theorem kronecker_isHermitian (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.kronecker A B).IsHermitian := by
  show (Matrix.kronecker A B)ᴴ = Matrix.kronecker A B
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker,
    show Aᴴ = A from hA.eq, show Bᴴ = B from hB.eq]

/-- The `n`-fold pairwise-product multiset `s^{⊗ n}`: each element is a product
of `n` elements drawn from `s`. -/
def tensorPowerMultiset (s : Multiset ℝ) : ℕ → Multiset ℝ
  | 0 => ({1} : Multiset ℝ)
  | n + 1 => s.bind fun x => (tensorPowerMultiset s n).map fun y => x * y

@[simp]
theorem tensorPowerMultiset_zero (s : Multiset ℝ) :
    tensorPowerMultiset s 0 = ({1} : Multiset ℝ) := rfl

@[simp]
theorem tensorPowerMultiset_succ (s : Multiset ℝ) (n : ℕ) :
    tensorPowerMultiset s (n + 1) =
      s.bind fun x => (tensorPowerMultiset s n).map fun y => x * y := rfl







/-! ## Spectra of finite block-diagonal Hermitian matrices -/



omit [Fintype a] [DecidableEq a] in
/-- A block-diagonal matrix with Hermitian blocks is Hermitian. -/
theorem blockDiagonal_isHermitian {ι : Type v} [Fintype ι] [DecidableEq ι]
    (M : ι → CMatrix a) (hM : ∀ x, (M x).IsHermitian) :
    (Matrix.blockDiagonal M).IsHermitian := by
  show (Matrix.blockDiagonal M)ᴴ = Matrix.blockDiagonal M
  rw [Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun x => (hM x).eq)



omit [Fintype a] [DecidableEq a] in
/-- Real scalar multiples of Hermitian matrices are Hermitian. -/
theorem smul_isHermitian_ofReal (c : ℝ) (A : CMatrix a) (hA : A.IsHermitian) :
    ((c : ℂ) • A).IsHermitian :=
  hA.smul (by
    show star ((c : ℂ)) = (c : ℂ)
    simp)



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


