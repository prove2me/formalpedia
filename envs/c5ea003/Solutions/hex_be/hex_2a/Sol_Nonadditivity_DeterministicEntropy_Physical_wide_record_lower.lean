-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.wide_record_lower
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:09.254434+00:00
-- url     : https://prove2.me/submissions/457258ca-46af-4fa4-9f71-8b98ef089ed9

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_af.hex_e7.Def_CapacityGap_CatalogueWideRows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_09.hex_76.Thm_Nonadditivity_PosteriorEntropy_weighted_posterior
import Theorems.hex_84.hex_21.Thm_Nonadditivity_SMRows_weighted_block_of_word
import Theorems.hex_43.hex_a0.Thm_Nonadditivity_SMRows_weighted_word_uniform
import Theorems.hex_43.hex_80.Thm_Nonadditivity_SMUniformRows_query_depth
import Theorems.hex_d4.hex_8b.Thm_Nonadditivity_SMUniformRows_transcript_conditional_le
import Theorems.hex_d2.hex_8b.Thm_Nonadditivity_SMUniformRows_transcript_information
import Theorems.hex_e3.hex_38.Thm_Nonadditivity_SMUniformRows_weighted_tested_fiber
import Theorems.hex_3b.hex_fe.Thm_Nonadditivity_SMUniformRows_weighted_transcript_entropy
import Theorems.hex_ca.hex_fd.Thm_QIT_State_cqState_reindex_prodComm_matrix
import Theorems.hex_8d.hex_f8.Thm_QIT_State_vonNeumann_eq_shannon_add_average_of_blockDiagonal

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]



































end Nonadditivity.AdjointPurity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]






































theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr


























end Nonadditivity.Affinity

end

/-! Exact chain rule and error bookkeeping at each node of a cq word
ensemble, including answers of probability zero. -/
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]





variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)











omit [DecidableEq X] in
theorem average_children (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    DensityMatrix.mixture (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
      (fun y => posterior p hp ρ (cell s f y)) = posterior p hp ρ s := by
  apply DensityMatrix.ext
  apply (smul_right_injective (Matrix d d ℂ) (show (mass p s:ℂ) ≠ 0 by exact_mod_cast h.ne'))
  simp only [DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
  have mul (y : Y) : (mass p s : ℂ) * (prob p s f y : ℂ) = mass p (cell s f y) := by
    rw [prob, Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  simp only [mul, weighted_posterior, cell_sum]





omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']







end Nonadditivity.PosteriorEntropy

end

/-! Holevo information of the uniform posterior on a prefix fiber. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]



theorem uniform_average (s : Finset X) (g : X → ℝ) :
    (∑ x, Bell.uniformOn s x * g x) = (∑ x ∈ s, g x) / s.card := by
  simp [Bell.uniformOn, ite_mul, inv_mul_eq_div, ← Finset.sum_div]

omit [Fintype X] [DecidableEq X] in
private theorem counting_mass (s : Finset X) : TreeBudget.mass (fun _ => (1 : ℝ)) s = s.card := by
  simp [TreeBudget.mass]



private theorem uniform_posterior (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    posterior (fun _ => 1) (fun _ => zero_le_one) ρ s =
      DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ := by
  apply DensityMatrix.ext
  have h : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    rw [counting_mass]
    exact_mod_cast hs.card_pos
  simp only [posterior, dif_pos h, DensityMatrix.mixture_matrix]
  simp only [counting_mass, one_div]
  rw [Finset.sum_coe_sort s (fun x => (((s.card : ℝ)⁻¹ : ℝ) : ℂ) • (ρ x).matrix)]
  simp [Bell.uniformOn, apply_ite Complex.ofReal, ite_smul]

theorem fiberInformation_uniform (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    fiberInformation ρ s = s.card *
      ((DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
      - ∑ x, Bell.uniformOn s x * (ρ x).vonNeumann) := by
  rw [fiberInformation, uniform_posterior ρ s hs, uniform_average]
  field_simp [show (s.card : ℝ) ≠ 0 by exact_mod_cast hs.card_pos.ne']



end Nonadditivity.SMUniformRows

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Classical-quantum states from ensembles

A classical-quantum (cq) state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x is built
from a finite ensemble by block-diagonal embedding of each member state in the
classical register, instantiating the cq-state decomposition in the source
material [Tomamichel2015FiniteResources, prelim.tex:617-624].
-/


open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace Ensemble





/-- Tracing out the classical register gives the ensemble's average state. -/
theorem partialTraceA_cqState (E : Ensemble ι a) :
    partialTraceA (E.cqState.matrix) = E.averageState.matrix := by
  ext j j'
  simp only [cqState_matrix, averageState_matrix, partialTraceA, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      fun x _ hx => by
        simp only [Matrix.single_apply, hx, if_false, and_self_iff, if_false, zero_mul,
          smul_zero]]
  simp only [Matrix.single_apply, and_self_iff, if_true, one_mul]

/-- The quantum marginal of an ensemble cq-state is the ensemble average state. -/
theorem cqState_marginalB_eq_averageState (E : Ensemble ι a) :
    E.cqState.marginalB = E.averageState := by
  apply State.ext
  exact partialTraceA_cqState E



end Ensemble

namespace Classical

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]















variable [Fintype a] [DecidableEq a]

































end Classical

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



/-- The eigenvalue multiset is invariant under a finite basis relabeling. -/
theorem eigenvalueMultiset_reindex {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : CMatrix α) (hM : M.IsHermitian) (e : α ≃ β) :
    eigenvalueMultiset (hM.submatrix e.symm) = eigenvalueMultiset hM := by
  have hchar :
      (M.submatrix e.symm e.symm).charpoly = M.charpoly := by
    simpa [Matrix.reindex] using Matrix.charpoly_reindex e M
  apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ))
    (RCLike.ofReal_injective (K := ℂ))
  unfold eigenvalueMultiset
  rw [Multiset.map_map, Multiset.map_map]
  rw [← (hM.submatrix e.symm).roots_charpoly_eq_eigenvalues,
    ← hM.roots_charpoly_eq_eigenvalues, hchar]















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

/-- Von Neumann entropy is invariant under a finite basis relabeling. -/
theorem vonNeumann_reindex {β : Type v} [Fintype β] [DecidableEq β]
    (ρ : State a) (e : a ≃ β) :
    vonNeumann (ρ.reindex e) = vonNeumann ρ := by
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset,
    vonNeumann_eq_neg_sum_eigenvalueMultiset]
  exact congrArg (fun s : Multiset ℝ => -((s.map xlog2).sum))
    (by simpa [State.reindex] using
      eigenvalueMultiset_reindex ρ.matrix ρ.pos.isHermitian e)







/-! ### `xlog2` of a product of nonneg reals

Multiplying by `Real.log 2 ≠ 0` eliminates the `if x = 0` branch in `xlog2`
and lets us use `Real.log_mul`, the cleanest way to split `xlog2 (x * y)`.
The `0 log 0 := 0` convention holds because `Real.log 0 = 0` and so
`0 * log 0 = 0`, removing the need for case analysis on zero eigenvalues. -/





/-! ### The Kronecker-pair multiset-sum identity (single recursion step) -/









/-! ### Entropy of classical-quantum states -/





/-- Entropy of an ensemble cq state:
`S(Σ_x p_x |x⟩⟨x| ⊗ ρ_x) = H(p) + Σ_x p_x S(ρ_x)`. -/
theorem cqState_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState =
      -(∑ x, xlog2 ((E.probs x : ℝ))) +
        ∑ x, (E.probs x : ℝ) * State.vonNeumann (E.states x) := by
  have hswap := State.vonNeumann_reindex E.cqState (Equiv.prodComm ι a)
  rw [← hswap]
  exact State.vonNeumann_eq_shannon_add_average_of_blockDiagonal
    (E.cqState.reindex (Equiv.prodComm ι a))
    (fun x => (E.probs x : ℝ)) E.states
    (fun x => NNReal.coe_nonneg (E.probs x))
    (cqState_reindex_prodComm_matrix E)



/-! ### Product-state entropy -/



/-! ### The tensor-power entropy-sum identity, by induction on `n` -/







/-! ### Main theorem: von Neumann entropy is additive under tensor powers -/



end State





/-- Top-level alias for the entropy expansion of an ensemble cq state. -/
theorem cqState_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState =
      -(∑ x, xlog2 ((E.probs x : ℝ))) +
        ∑ x, (E.probs x : ℝ) * State.vonNeumann (E.states x) :=
  State.cqState_vonNeumann E

end

end QIT

end

/-! Strong subadditivity for the classical answers of independent rows and
their common quantum memory. Entropies below are in nats. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Channels PosteriorEntropy Finset
open FlagEntropy (toState toState_entropy)
open scoped Classical Matrix NNReal

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d]







omit [Fintype Y] [Nonempty Y] in
private theorem scale_prob (s : Finset X) (hs : s.Nonempty) (f : X → Y) (y : Y) :
    (s.card:ℝ)*prob (fun _ => 1) s f y = (cell s f y).card := by
  simpa only [Nonadditivity.SMUniformRows.count_mass] using weighted_probability _ s f (Nonadditivity.SMUniformRows.positive_mass s hs) y



omit [Nonempty Y] [Nonempty d] in
private theorem tag_entry (f : X → Y) (ρ : X → DensityMatrix d) (x : X) (a b : Y) (i j : d) :
    (Nonadditivity.SMUniformRows.tagged f ρ x).matrix (a,i) (b,j) =
      if f x = a ∧ f x = b then (ρ x).matrix i j else 0 := by
  simp [Nonadditivity.SMUniformRows.tagged, QIT.Classical.basisState_prod_matrix_apply,Matrix.single_apply,ite_mul,toState]

private theorem avg_entry {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (i j : D) :
    (s.card:ℂ)*(Nonadditivity.SMUniformRows.average ρ s).matrix i j = ∑ x ∈ s, (ρ x).matrix i j := by
  have h := congrArg (fun A : Matrix D D ℂ => A i j)
    (weighted_posterior (fun _ => 1) (fun _ => zero_le_one) ρ s)
  simpa only [Nonadditivity.SMUniformRows.count_mass, Complex.ofReal_natCast, Complex.ofReal_one, one_smul,
    Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul] using h



omit [Nonempty Y] in
private theorem avg_ensemble {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (hs : s.Nonempty) (f : X → Y) :
    (Nonadditivity.SMUniformRows.ensemble ρ s hs f).averageState = toState (Nonadditivity.SMUniformRows.average ρ s) := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix]
  change _ = (posterior (fun _ => 1) (fun _ => zero_le_one) ρ s).matrix
  rw [← average_children _ _ ρ s f (Nonadditivity.SMUniformRows.positive_mass s hs)]
  ext i j : 1
  simp [Nonadditivity.SMUniformRows.ensemble, toState, DensityMatrix.mixture_matrix,Matrix.sum_apply, Matrix.smul_apply,
    NNReal.smul_def, Complex.real_smul]
  rfl

private theorem cq_ensemble (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    toState (Nonadditivity.SMUniformRows.average (Nonadditivity.SMUniformRows.tagged f ρ) s) = (Nonadditivity.SMUniformRows.ensemble ρ s hs f).cqState := by
  apply QIT.State.ext
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  change (Nonadditivity.SMUniformRows.average (Nonadditivity.SMUniformRows.tagged f ρ) s).matrix (a,i) (b,j) =
    QIT.Classical.block (Nonadditivity.SMUniformRows.ensemble ρ s hs f).cqState.matrix a b i j
  have hsc : (s.card:ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  apply mul_left_cancel₀ hsc
  rw [avg_entry]
  by_cases hab : a=b
  · subst b
    rw [QIT.Classical.cqState_block_self]
    change _ = (s.card:ℂ)*((prob (fun _ => 1) s f a :ℂ)*(Nonadditivity.SMUniformRows.average ρ (cell s f a)).matrix i j)
    have scale := congrArg Complex.ofReal (scale_prob s hs f a)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at scale
    rw [← mul_assoc,scale,avg_entry]
    simp [tag_entry,cell,Finset.sum_filter]
  · rw [QIT.Classical.cqState_block_ne _ hab]
    change _ = (s.card:ℂ)*0
    rw [mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    rw [tag_entry, if_neg (fun h => hab (h.1.symm.trans h.2))]



omit [Nonempty Y] in
private theorem avg_weighted_entropy (f : X → Y) (ρ : X → DensityMatrix d)
    (s : Finset X) (hs : s.Nonempty) :
    (s.card:ℝ)*(∑ y, prob (fun _ => 1) s f y * (Nonadditivity.SMUniformRows.average ρ (cell s f y)).vonNeumann) =
      ∑ y, (cell s f y).card*(Nonadditivity.SMUniformRows.average ρ (cell s f y)).vonNeumann := by
  simp only [Finset.mul_sum,←mul_assoc,scale_prob s hs]

/-- The classical entropy of one answer less the corresponding gain of
Holevo information is its conditional entropy given Z. -/
theorem rowConditional_eq (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    rowConditional f ρ s = s.card * shannon (prob (fun _ => 1) s f) -
      (fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rowConditional,fiberInformation,cell]
  rw [rowConditional,cq_ensemble f ρ s hs,QIT.State.conditionalEntropy_eq,
    QIT.Ensemble.cqState_marginalB_eq_averageState,avg_ensemble,QIT.cqState_vonNeumann]
  change (s.card:ℝ)*(((-(∑ y, QIT.xlog2 (prob (fun _ => 1) s f y))) +
      (∑ y, prob (fun _ => 1) s f y*(toState (Nonadditivity.SMUniformRows.average ρ (cell s f y))).vonNeumann) -
      (toState (Nonadditivity.SMUniformRows.average ρ s)).vonNeumann)*Real.log 2) = _
  rw [sub_mul,add_mul,FlagEntropy.shannon_bits_to_nats,Finset.sum_mul,toState_entropy]
  simp only [mul_assoc,toState_entropy, fiberInformation,Finset.sum_sub_distrib,cell_sum]
  linarith only [avg_weighted_entropy f ρ s hs]



end Nonadditivity.SMUniformRows

end

/-! Weighted row recovery controls each posterior support, while the packing condition
controls conditional entropy given the memory. Their difference gives the row-query bound. -/

noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B : ℕ}

private theorem wide_row_margin (hp : 1 < p) {H : ℝ} (big : 336 ≤ Real.log p)
    (hH : Real.log H ≤ Real.log p/2) : 0.424*Real.log p + Real.log H + Real.log 2 ≤
    (0.93*Real.log p-Real.log 2)*(1-1/(p:ℝ)) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have sqrtlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pp)
  rw [Real.log_sqrt pp.le] at sqrtlog
  have largeRoot : 169 ≤ Real.sqrt p := by linarith only [big,sqrtlog]
  have largeP : 10000 ≤ (p:ℝ) := by
    nlinarith only [largeRoot,mul_self_le_mul_self (by norm_num : (0:ℝ)≤169) largeRoot,Real.sq_sqrt pp.le]
  have recip : 1/(p:ℝ) ≤ 1/10000 := (div_le_iff₀ pp).mpr (by linarith only [largeP])
  have cpos : 0 ≤ 0.93*Real.log p-Real.log 2 := by linarith only [big,Real.log_two_lt_d9]
  have loss := mul_le_mul_of_nonneg_left recip cpos
  linarith only [big,hH,loss,Real.log_two_lt_d9]

/-- The input is uniform on s. The classical lower bound and the conditional
entropy upper bound refer to precisely the same randomly selected row tuple
and the same quantum register. -/
private theorem wide_transcript_gain (hp : 1 < p) (hq : 0 < q)
    (hbig : 336 ≤ Real.log p) (cardY : Fintype.card Y = p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ))
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*Real.log p) -
      ∑ x ∈ s, ((Real.log p - Real.log H) / q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)))
      ≤ fiberInformation ρ s := by
  let L := Real.log p
  let V := L - Real.log H
  let e (i : Fin q) (x : X) := 1-((ρ x).matrix * E i (f i x)).trace.re
  let cost (x : X) := (V/q)*(∑ i,e i x)
  let C := (∑ r : Fin ℓ → Fin q, rowConditional (answers f r) ρ s)/(q:ℝ)^ℓ
  let A := (∑ r : Fin ℓ → Fin q, shannon (prob (fun _ => 1) s (answers f r)))/(q:ℝ)^ℓ
  have tested (i : Fin q) : rowConditional (f i) ρ s ≤
      s.card*(Real.log H + Real.log 2) + V*(∑ x ∈ s,e i x) := by
    have hi  := weighted_tested_fiber ρ s (f i) (E i) (lo i) (hi i) H hH (pack i)
    rw [cardY] at hi
    rw [rowConditional_eq]
    dsimp only [V,L,e]
    linarith only [hi]
  have root : (∑ i, rowConditional (f i) ρ s)/(q:ℝ) ≤
      s.card*(Real.log H + Real.log 2) + (∑ x ∈ s,cost x) := by
    have all := Finset.sum_le_sum (s:=univ) (fun i _ => tested i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at all
    have charge : (q:ℝ)*(∑ x ∈ s,cost x) = V*(∑ i, ∑ x ∈ s,e i x) := by
      dsimp only [cost]
      rw [← Finset.mul_sum,Finset.sum_comm,←mul_assoc]
      field_simp
    apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
    linarith only [all,charge]
  have klass : (0.93*L-Real.log 2)*(1-1/(p:ℝ))*(ℓ:ℝ) ≤ A :=
    weighted_transcript_entropy hbig hp hq cardY f recovers s hs ℓ depth
  have condition : C ≤ (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/(q:ℝ)) :=
    transcript_conditional_le f hq ρ s ℓ
  have dpi : s.card*A-C ≤ fiberInformation ρ s := transcript_information f hq ρ s ℓ
  have coef := mul_le_mul_of_nonneg_left (wide_row_margin hp hbig smallH)
    (show 0≤(s.card:ℝ)*(ℓ:ℝ) by positivity)
  change (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*L) - ∑ x ∈ s,cost x) ≤ _
  change (s.card:ℝ)*ℓ*((0.424:ℝ)*L + Real.log H + Real.log 2) ≤
    (s.card:ℝ)*ℓ*((0.93*L-Real.log 2)*(1-1/(p:ℝ))) at coef
  linarith only [coef,dpi,condition,mul_le_mul_of_nonneg_left klass (Nat.cast_nonneg (α:=ℝ) s.card),
    mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) ℓ)]

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B b : ℕ}

/-- Uniform support step in the row-query proof. The quantum system, tests, and set of words are
fixed throughout the independent row draws. Only the uniformity of the word
law on this set is used. -/
private theorem wide_support_information (hp : 1 < p) (hq : 0 < q) (hB : 0 < B)
    (hbig : 336 ≤ Real.log p) (cardY : Fintype.card Y = p) (words : Fintype.card X ≤ p^b)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ)) (s : Finset X) (hs : s.Nonempty) :
    (0.424:ℝ)*(Real.log s.card - Real.log (B:ℝ) - Real.log p)
       - ((b:ℝ)*(Real.log p-Real.log H)/q) * (∑ x, Bell.uniformOn s x *
         (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))) ≤
      (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann := by
  let L := Real.log p
  let V := L - Real.log H
  let cost (x : X) := (V/q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hp.le)
  have costpos (x : X) : 0 ≤ cost x := by
    apply mul_nonneg (div_nonneg (show 0≤V by dsimp [V]; linarith only [hL,smallH]) (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    simpa only [Matrix.mul_one, (ρ x).normalized, Complex.one_re] using
      Affinity.trace_mono _ (ρ x).positive (hi i (f i x))
  obtain ⟨ℓ,hb,rangeLog,depth⟩ := query_depth hp hB hs.card_pos ((Finset.card_le_univ s).trans words)
  have bound := wide_transcript_gain hp hq hbig cardY f recovers ρ E lo hi H hH
    smallH pack s hs ℓ depth
  let χ := (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann
  rw [fiberInformation_uniform ρ s hs] at bound
  change (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*L) - ∑ x ∈ s, cost x) ≤ s.card*χ at bound
  have sc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have charge : (∑ x ∈ s, cost x) = s.card * (∑ x, Bell.uniformOn s x * cost x) := by
    rw [uniform_average,mul_div_cancel₀ _ sc.ne']
  rw [charge] at bound
  have step : (0.424:ℝ)*(ℓ*L) - ℓ*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    apply (mul_le_mul_iff_of_pos_left sc).mp
    linarith only [bound]
  have posmean := Finset.sum_nonneg (s:=univ) (fun x _ => mul_nonneg (uniform_nonneg s x) (costpos x))
  have bcost := mul_le_mul_of_nonneg_right (show (ℓ:ℝ) ≤ b by exact_mod_cast hb) posmean
  have replace : (0.424:ℝ)*(Real.log s.card - Real.log (B:ℝ) - L) -
      b*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    linarith only [rangeLog,step,bcost]
  have mean : (∑ x, Bell.uniformOn s x * cost x) =
      (V/q) * ∑ x, Bell.uniformOn s x * (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by dsimp [cost]; ring
  rw [mean] at replace
  simpa only [V, L, mul_div_assoc, mul_assoc] using replace

end Nonadditivity.SMUniformRows

open Finset Nonadditivity Nonadditivity.Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- SM, information from independent row queries. The alphabet contains all
words of length b. The tests are applied to the word's conditional state and
the entropy on the right is the Holevo information in nats. -/
theorem Nonadditivity.SMRows.wide_word_information
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 336 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : NonadditiveList.WeightedRecovers f p B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.log H ≤ Real.log p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (0.424 : ℝ) * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B : ℝ) - Real.log p) -
        ((b : ℝ)*(Real.log p-Real.log H)/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  refine SMRows.weighted_word_uniform w hw hs ρ (Real.log p-Real.log H)
    (fun i x => 1-((ρ x).matrix * E i (f i x)).trace.re) (fun S hS => ?_)
  have recovered : NonadditiveList.WeightedRecovers f p B := lists
  have alphabet : Fintype.card (ZMod p) = p := ZMod.card p
  have words : Fintype.card (Fin b → ZMod p) ≤ p^b := by simp [ZMod.card]
  exact SMUniformRows.wide_support_information hp hq hB large alphabet words f recovered
    ρ E pos contractive H hH small packing S hS

namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical MatrixOrder ComplexOrder

theorem wide_block_information {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (hL : (336:ℝ) ≤ Real.log p) (hB : 0 < B) (k : ℝ) (hk : 1 ≤ k)
    (hsmall : Real.log k ≤ Real.log p / 2) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 1.07*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₀ : ∀ j i y,0 ≤ E j i y) (h₁ : ∀ j i y, E j i y ≤ 1)
    (pack : ∀ j ∈ reg,∀ i, ∑ y,E j i y ≤ k • (1 : Matrix d d ℂ))
    (recover : ∀ j ∈ reg, NonadditiveList.WeightedRecovers (g j) p B) :
    0.424 * shannon w -
        ((n:ℝ)*(0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.424*m*Real.log p)) -
        1.07*t*(Real.log p-Real.log k)*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  apply weighted_block_of_word (Real.log p-Real.log k) (by linarith only [hsmall,hL]) hB b q reg hq hb ratio ht w hw hs ρ f inj g E h₁
  intro j hj v hv sumv σ
  exact wide_word_information (Fact.out : p.Prime).one_lt hL (hq j hj) hB (g j) (recover j hj)
    v hv sumv σ (E j) (h₀ j) (h₁ j) k hk hsmall (pack j hj)

end Nonadditivity.SMRows

end

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool



























section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)







theorem separates (x y : W A b c) (h : ∀ j, coordinate A b c j x=coordinate A b c j y) : x=y :=
  (words A b c).symm.injective (funext h)





end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder


namespace Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)








end Record







variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]




variable (Y : CoreTensor.Representation (F A) d)






end Nonadditivity.DeterministicEntropy.Physical

end

/-! Linearity and normalization of the joint mask and restoration law. -/
noncomputable section
namespace Nonadditivity.IntegratedRecovery
open MaskDerivative RegularMasks

theorem joint_add {s : ℕ} (l t : ℝ) (f g : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => f b c+g b c) = joint l t f+joint l t g := by
  simp only [joint,mean,mul_add,Finset.sum_add_distrib]

theorem joint_scale {s : ℕ} (l t a : ℝ) (f : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => a*f b c)=a*joint l t f := by
  have scale {k : ℕ} (g : (Fin k → Bool) → ℝ) (v : ℝ) :
      mean (fun b => a*g b) v = a*mean g v := by
    simp only [mean,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  simp only [joint,scale]

theorem joint_first {s : ℕ} (l t : ℝ) (f : (Fin s → Bool) → ℝ) :
    joint l t (fun b _ => f b)=mean f l := by
  simp only [joint,mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]

theorem joint_const {s : ℕ} (l t a : ℝ) :
    joint (m:=s) l t (fun _ _ => a)=a := by
  rw [joint_first]
  simp only [mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]

end Nonadditivity.IntegratedRecovery

end

/-! The entropy left in the completed core is bounded in nats by the same
near-contact deficit that forces the word entropy lower bound. -/
noncomputable section
namespace Nonadditivity.MemoryBudget
open MaskDerivative MaskCounts PhysicalSprinkling Finset
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_le {f g : Mask → ℝ} {l : ℝ} (hl : l∈Set.Icc 0 1) (h : ∀ b, f b≤g b) :
    mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2])





end Nonadditivity.MemoryBudget

end

/-! The heterogeneous Fourier record obeys the list-recovery row lower bound,
including its exact finite-dimensional counting penalty. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset LocalChart RegularMasks IntegratedRecovery SchurRectangle
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n B : ℕ} [Fact p.Prime]



private theorem wide_per_mask (A : Fin n → RecoveryFrame p m) (hm : 0 < m)
    (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L) (hB : 0 < B)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J B) (R : Assignment A) (packed : R.Packed Q.root)
    (b c : Fin (n*m) → Bool) :
    let t := 15/Real.log (p:ℝ)
    let reg := currentRegularBlocks A t b c
    0.424*Entropy.shannon (R b c).prob -
      (n*currentPerBlock p m B + regᶜ.card*(0.424*m*Real.log p)) -
      1.07*t*Q.theta*(∑ j, ∑ i, (R b c).error j i) ≤ (R b c).information := by
  intro t reg
  let added j := (positions (color A b c j) 1).card
  have hL : 0 < Real.log (p:ℝ) := by rw [← Q.L_eq]; linarith only [big]
  have ht : 0 < t := div_pos (by norm_num) hL
  have shape (j : Fin n) (hj : j ∈ reg) :
      0.47*(m:ℝ) ≤ q A b c j ∧ (added j : ℝ) ≤ 0.501*t*m := (mem_filter.mp hj).2
  have positive (j : Fin n) (hj : j ∈ reg) : 0 < q A b c j := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 0.47*(m:ℝ)) (shape j hj).1)
  have bound (j : Fin n) : added j ≤ m :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have ratio (j : Fin n) (hj : j∈reg) : (added j : ℝ) ≤ 1.07*t*q A b c j := by
    linarith only [(shape j hj).2, mul_le_mul_of_nonneg_left (shape j hj).1 ht.le]
  have recovers (j : Fin n) (hj : j∈reg) :
      NonadditiveList.WeightedRecovers (fun i x => parity A b c j i x) p B := by
    have cols : (added j:ℝ)*Real.log p ≤ 7.515*m := by
      have bd := mul_le_mul_of_nonneg_right (shape j hj).2 hL.le
      have eq : 0.501*t*m*Real.log p = 7.515*m := by dsimp [t]; field_simp; ring
      rw [eq] at bd
      exact bd
    exact lists j (color A b c j) (shape j hj).1 cols (invertible A b c j)
  have cap : 1 ≤ Q.root := by
    rw [Q.root_eq]
    exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have theta : Q.theta = Real.log p-Real.log Q.root := by
    rw [Q.theta_eq,Real.log_div (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (by linarith only [cap])]
  rw [theta]
  exact SMRows.wide_block_information (Q.L_eq ▸ big) hB Q.root cap (Q.L_eq ▸ Q.log_root)
    added (q A b c) reg positive bound ratio ht.le (R b c).prob (R b c).prob_nonneg
    (R b c).unitMass (R b c).density (coordinate A b c) (separates A b c)
    (fun j i x => parity A b c j i x) (R b c).effect
    (fun j i y => ((packed b c).1 j i y).1) (fun j i y => ((packed b c).1 j i y).2)
    (fun j _ => (packed b c).2 j) recovers



end Nonadditivity.DeterministicEntropy.Physical

end

/-! The heterogeneous Fourier record obeys the list-recovery row lower bound,
including its exact finite-dimensional counting penalty. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical
open Finset LocalChart RegularMasks IntegratedRecovery SchurRectangle
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n B : ℕ} [Fact p.Prime]

theorem solution (A : Fin n → RecoveryFrame p m) (hm : 0 < m) (hn : 0 < n)
    (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L) (hB : 0 < B)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J B) (R : Assignment A) (packed : R.Packed Q.root) :
    let t := 15/Real.log (p:ℝ)
    let frac := joint Q.l t (fun b c : Fin (n*m) → Bool =>
      ((currentRegularBlocks A t b c)ᶜ.card : ℝ))/(n:ℝ)
    0.424*R.wordRate Q.l t -
      (currentPerBlock p m B/m + frac*(0.424*Real.log p)) -
      1.07*t*Q.theta*R.errorRate Q.l t ≤ R.infoRate Q.l t := by
  intro t frac
  let L := Real.log (p:ℝ)
  let D (b c : Fin (n*m) → Bool) : ℝ := (currentRegularBlocks A t b c)ᶜ.card
  let W (b c) := Entropy.shannon (R b c).prob
  let I (b c) := (R b c).information
  let E (b c) := ∑ j, ∑ i, (R b c).error j i
  have point (b c) : 0.424*W b c ≤ I b c + (n*currentPerBlock p m B) +
      (0.424*m*L)*D b c + (1.07*t*Q.theta)*E b c := by
    have h := wide_per_mask A hm Q big hB lists R packed b c
    change 0.424*W b c - (n*currentPerBlock p m B + D b c*(0.424*m*L)) -
      1.07*t*Q.theta*E b c ≤ I b c at h
    linarith only [h]
  have hl : Q.l ∈ Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo], by linarith only [Q.retention_hi]⟩
  have lp : 0 < L := by dsimp [L]; rw [← Q.L_eq]; linarith only [big]
  have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg (by norm_num) lp.le, (div_le_iff₀ lp).2 (by
    dsimp [L]; rw [← Q.L_eq]; linarith only [big])⟩
  have avg : joint Q.l t (fun b c => 0.424*W b c) ≤
      joint Q.l t (fun b c => I b c + (n*currentPerBlock p m B) +
        (0.424*m*L)*D b c + (1.07*t*Q.theta)*E b c) :=
    MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  rw [joint_scale, joint_add, joint_add, joint_add, joint_const, joint_scale, joint_scale] at avg
  have pn := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have pm := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  change 0.424*(joint Q.l t W / ((n*m:ℕ):ℝ)) -
    (currentPerBlock p m B/m + joint Q.l t D/n*(0.424*L)) -
    1.07*t*Q.theta*(joint Q.l t E / ((n*m:ℕ):ℝ)) ≤ joint Q.l t I / ((n*m:ℕ):ℝ)
  push_cast
  apply (mul_le_mul_iff_of_pos_right (mul_pos pn pm)).mp
  field_simp [pn.ne', pm.ne']
  linarith only [avg]
