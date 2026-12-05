-- Prove2me | solution 1 for QIT.State.vonNeumann_eq_shannon_add_average_of_blockDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:36.31331+00:00
-- url     : https://prove2.me/submissions/2838c332-c499-4083-a965-89413cb7df00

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
import Theorems.hex_06.hex_37.Thm_QIT_eigenvalueMultiset_blockDiagonal
import Theorems.hex_7d.hex_f1.Thm_QIT_eigenvalueMultiset_smul_ofReal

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















end State



namespace State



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

section

open scoped ComplexOrder MatrixOrder

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## Eigenvalue multisets of Hermitian matrices -/

/-- The eigenvalue multiset is invariant under a propositional matrix equality
and under the choice of `IsHermitian` proof (the latter by proof irrelevance,
since `Matrix.IsHermitian` is a `Prop`). This transports a spectral statement
across an equation `M₁ = M₂` so that, e.g., the diagonal-spectrum lemma can be
applied to a state whose matrix is propositionally — not definitionally —
diagonal. -/
lemma eigenvalueMultiset_eq_of_eq {n : Type u} [Fintype n] [DecidableEq n]
    {M₁ M₂ : CMatrix n} (heq : M₁ = M₂)
    (hH : M₁.IsHermitian) (hH' : M₂.IsHermitian) :
    eigenvalueMultiset hH = eigenvalueMultiset hH' := by
  subst heq
  rfl

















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

/-- `Multiset.sum (s.bind f) = (s.map (Multiset.sum ∘ f)).sum`. Standard
sum-over-disjoint-union identity for multisets (mathlib does not name it
for the additive fold). -/
lemma multiset_sum_bind {α : Type*} {β : Type*} [AddCommMonoid β]
    (s : Multiset α) (f : α → Multiset β) :
    (s.bind f).sum = (s.map fun a => (f a).sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, ih,
        Multiset.map_cons, Multiset.sum_cons]

/-- `(s.map (· * c)).sum = s.sum * c` for a non-unital semiring. mathlib's
`Multiset.sum_mul` exists only for the additive monoid of multisets, not as
this pointwise-scaling identity, so we name it here. -/
lemma multiset_sum_mul_const {α : Type*} {R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Multiset α) (f : α → R) (c : R) :
    (s.map fun a => f a * c).sum = (s.map f).sum * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih, show (f a + (Multiset.map f s).sum) * c =
        f a * c + (Multiset.map f s).sum * c from add_mul _ _ _]

/-- `(s.map (f + g)).sum = (s.map f).sum + (s.map g).sum`. The Multiset
analogue of `Finset.sum_add_distrib`. -/
lemma multiset_sum_add_distrib {α : Type*} {R : Type*} [AddCommMonoid R]
    (s : Multiset α) (f g : α → R) :
    (s.map fun a => f a + g a).sum = (s.map f).sum + (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih, add_add_add_comm]

namespace State

/-! ### Bridges between `vonNeumann` and the eigenvalue multiset -/



/-- The eigenvalue multiset of a density state sums to 1 (trace-1). -/
lemma eigenvalueMultiset_sum (ρ : State a) :
    (eigenvalueMultiset ρ.pos.isHermitian).sum = 1 := by
  have hc : ∑ i, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ) = 1 :=
    ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  have hreal : ∑ i, ρ.pos.isHermitian.eigenvalues i = 1 :=
    Complex.ofReal_injective (by simpa using hc)
  show (Multiset.map ρ.pos.isHermitian.eigenvalues Finset.univ.val).sum = 1
  exact (Finset.sum_eq_multiset_sum (s := Finset.univ)
            (f := ρ.pos.isHermitian.eigenvalues)).symm.trans hreal

/-- All eigenvalues of a density state are nonneg. -/
lemma eigenvalueMultiset_nonneg (ρ : State a) :
    ∀ x ∈ eigenvalueMultiset ρ.pos.isHermitian, 0 ≤ x := by
  rw [eigenvalueMultiset]
  simp only [Multiset.mem_map, Finset.mem_val]
  rintro x ⟨i, _, rfl⟩
  exact ρ.pos.eigenvalues_nonneg i



/-! ### `xlog2` of a product of nonneg reals

Multiplying by `Real.log 2 ≠ 0` eliminates the `if x = 0` branch in `xlog2`
and lets us use `Real.log_mul`, the cleanest way to split `xlog2 (x * y)`.
The `0 log 0 := 0` convention holds because `Real.log 0 = 0` and so
`0 * log 0 = 0`, removing the need for case analysis on zero eigenvalues. -/

/-- `xlog2 x * Real.log 2 = x * Real.log x` for `0 ≤ x`. -/
private lemma xlog2_mul_log2_self {x : ℝ} (hx : 0 ≤ x) :
    xlog2 x * Real.log 2 = x * Real.log x := by
  by_cases hzx : x = 0
  · simp [xlog2, hzx, Real.log_zero]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    simp only [xlog2, if_neg (ne_of_gt hxp), log2]
    field_simp

/-- For nonneg `x, y`, the entropy-split identity (each side times
`Real.log 2`):
`xlog2 (x * y) · log 2 = y · (xlog2 x · log 2) + x · (xlog2 y · log 2)`. -/
private lemma xlog2_mul_split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xlog2 (x * y) * Real.log 2 =
      y * (xlog2 x * Real.log 2) + x * (xlog2 y * Real.log 2) := by
  rw [xlog2_mul_log2_self (mul_nonneg hx hy), xlog2_mul_log2_self hx,
      xlog2_mul_log2_self hy]
  by_cases hzx : x = 0 <;> by_cases hzy : y = 0
  · simp [hzx, hzy, Real.log_zero]
  · simp only [hzx, zero_mul, Real.log_zero, mul_zero]; ring
  · simp only [hzy, mul_zero, Real.log_zero, mul_zero]; ring
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hzy)
    rw [Real.log_mul (ne_of_gt hxp) (ne_of_gt hyp)]
    ring

/-! ### The Kronecker-pair multiset-sum identity (single recursion step) -/

/-- Inner sum: `∑_{y ∈ t} xlog2 (x * y) · log 2 =
x · (∑_t xlog2 · log 2) + (∑_t y) · (xlog2 x · log 2)`. -/
private lemma xlog2_sum_inner (t : Multiset ℝ) (x : ℝ)
    (hx : 0 ≤ x) (ht : ∀ y ∈ t, 0 ≤ y) :
    (t.map (fun y => xlog2 (x * y))).sum * Real.log 2 =
      x * ((t.map xlog2).sum * Real.log 2) +
        t.sum * (xlog2 x * Real.log 2) := by
  -- (1) Pull the `· Real.log 2` inside the sum.
  rw [← multiset_sum_mul_const]
  -- (2) Per-element congruence via the product-split identity.
  rw [Multiset.map_congr rfl (fun y hy => xlog2_mul_split hx (ht y hy))]
  -- (3) Distribute over `+`, then factor each summand by a constant.
  rw [multiset_sum_add_distrib]
  · -- First summand: Σ_y y * (xlog2 x * log 2) = (Σ_y y) * (xlog2 x * log 2)
    rw [multiset_sum_mul_const, Multiset.map_id']
    -- Second summand: reorder x * (xlog2 y * log 2) into xlog2 y * (x * log 2),
    -- then factor out (x * log 2) via `multiset_sum_mul_const`.
    rw [Multiset.map_congr rfl (fun y _ =>
        (by ring : x * (xlog2 y * Real.log 2) = xlog2 y * (x * Real.log 2)))]
    rw [multiset_sum_mul_const]
    ring

/-- Entropy summand for a scaled state spectrum:
`Σ_λ xlog₂ (pλ) = p Σ_λ xlog₂ λ + xlog₂ p` for a trace-one spectrum. -/
private lemma xlog2_sum_scaled_state_spectrum (p : ℝ) (ρ : State a) (hp : 0 ≤ p) :
    (Multiset.map (fun (x : ℝ) => xlog2 (p * x))
        (eigenvalueMultiset ρ.pos.isHermitian)).sum =
      p * (Multiset.map xlog2 (eigenvalueMultiset ρ.pos.isHermitian)).sum +
        xlog2 p := by
  let s : Multiset ℝ := eigenvalueMultiset ρ.pos.isHermitian
  have hLog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hScaled :
      (Multiset.map (fun (x : ℝ) => xlog2 (p * x)) s).sum * Real.log 2 =
        (p * (Multiset.map xlog2 s).sum + xlog2 p) * Real.log 2 := by
    have hInner := xlog2_sum_inner s p hp (by
      intro y hy
      exact State.eigenvalueMultiset_nonneg ρ y (by simpa [s] using hy))
    rw [show s.sum = 1 by simpa [s] using State.eigenvalueMultiset_sum ρ] at hInner
    simpa [s, add_mul, mul_assoc] using hInner
  exact mul_right_cancel₀ hLog2 hScaled

/-- Sum of `xlog₂` over a cq block spectrum, written as a finite sum over
classical labels. -/
private lemma xlog2_sum_cq_block_spectrum {ι : Type v}
    [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (σ : ι → State a)
    (hp : ∀ x, 0 ≤ p x) :
    (Multiset.map xlog2
        (Finset.univ.val.bind fun x =>
          Multiset.map (fun (y : ℝ) => p x * y)
            (eigenvalueMultiset (σ x).pos.isHermitian))).sum =
      ∑ x, (p x *
          (Multiset.map xlog2 (eigenvalueMultiset (σ x).pos.isHermitian)).sum +
        xlog2 (p x)) := by
  rw [Multiset.map_bind, multiset_sum_bind]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
    xlog2_sum_scaled_state_spectrum (p x) (σ x) (hp x))



/-! ### Entropy of classical-quantum states -/









/-! ### Product-state entropy -/



/-! ### The tensor-power entropy-sum identity, by induction on `n` -/







/-! ### Main theorem: von Neumann entropy is additive under tensor powers -/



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



















/-! ## Spectra of finite block-diagonal Hermitian matrices -/











/-! ## The tensor-power spectrum -/

namespace QIT.State



end QIT.State

/-! ## Von Neumann entropy additivity under tensor powers

For a density state `ρ`, `S(ρ^{⊗ n}) = n · S(ρ)`. The proof rewrites the
entropy (a sum over the eigenvalue multiset) via the Kronecker-spectrum
theorem above, then expands `xlog2(∏ λⱼ)` using `log(∏ λⱼ) = Σⱼ log λⱼ`
(with the `0 log 0 := 0` convention absorbing the zero-eigenvalue case);
each single-system eigenvalue then appears in `|spec(ρ)|^{n-1}` tuples and
the trace-1 normalization `Σ λ = 1` collapses the cross-terms, leaving
`n · S(ρ)` [Wilde2011Qst, qit-notes.tex:1888-1920]. -/







open QIT
open QIT.State

/-! ### Bridges between `vonNeumann` and the eigenvalue multiset -/









/-! ### `xlog2` of a product of nonneg reals

Multiplying by `Real.log 2 ≠ 0` eliminates the `if x = 0` branch in `xlog2`
and lets us use `Real.log_mul`, the cleanest way to split `xlog2 (x * y)`.
The `0 log 0 := 0` convention holds because `Real.log 0 = 0` and so
`0 * log 0 = 0`, removing the need for case analysis on zero eigenvalues. -/





/-! ### The Kronecker-pair multiset-sum identity (single recursion step) -/

theorem solution {ι : Type v}
    [Fintype ι] [DecidableEq ι]
    (ρ : State (Prod a ι)) (p : ι → ℝ) (σ : ι → State a)
    (hp : ∀ x, 0 ≤ p x)
    (hρ : ρ.matrix = Matrix.blockDiagonal fun x => (p x : ℂ) • (σ x).matrix) :
    ρ.vonNeumann = -(∑ x, xlog2 (p x)) + ∑ x, p x * (σ x).vonNeumann := by
  let blocks : ι → CMatrix a := fun x => (p x : ℂ) • (σ x).matrix
  let hBlocks : ∀ x, (blocks x).IsHermitian :=
    fun x => smul_isHermitian_ofReal (p x) (σ x).matrix (σ x).pos.isHermitian
  have hBD : (Matrix.blockDiagonal blocks).IsHermitian :=
    blockDiagonal_isHermitian blocks hBlocks
  have hSpec :
      eigenvalueMultiset ρ.pos.isHermitian =
        Finset.univ.val.bind fun x =>
          Multiset.map (fun (y : ℝ) => p x * y)
            (eigenvalueMultiset (σ x).pos.isHermitian) := by
    rw [eigenvalueMultiset_eq_of_eq hρ ρ.pos.isHermitian hBD]
    rw [eigenvalueMultiset_blockDiagonal blocks hBlocks]
    exact Multiset.bind_congr fun x _ => by
      simpa [blocks, hBlocks] using
        eigenvalueMultiset_smul_ofReal (p x) (σ x).matrix (σ x).pos.isHermitian
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset, hSpec]
  rw [xlog2_sum_cq_block_spectrum p σ hp]
  simp_rw [vonNeumann_eq_neg_sum_eigenvalueMultiset]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_neg]
  rw [Finset.sum_neg_distrib]
  ring_nf
