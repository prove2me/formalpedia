-- Prove2me | solution 1 for Nonadditivity.SMUniformRows.transcript_conditional_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:57.474847+00:00
-- url     : https://prove2.me/submissions/2b558a90-2a15-4a49-af80-dd598119bddd

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_37.hex_93.Def_CapacityGap_SMUniformRowsSSA
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Theorems.hex_b5.hex_de.Thm_Nonadditivity_PosteriorEntropy_entropy_chain
import Theorems.hex_09.hex_76.Thm_Nonadditivity_PosteriorEntropy_weighted_posterior
import Theorems.hex_e9.hex_f6.Thm_Nonadditivity_SMUniformRows_freshRow_transcripts
import Theorems.hex_e6.hex_42.Thm_QIT_State_conditionalEntropy_concave
import Theorems.hex_ca.hex_fd.Thm_QIT_State_cqState_reindex_prodComm_matrix
import Theorems.hex_8d.hex_f8.Thm_QIT_State_vonNeumann_eq_shannon_add_average_of_blockDiagonal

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

/-- Quantum strong subadditivity: revealing a previous classical answer can
only decrease the mean conditional entropy of the next answer. -/
theorem conditional_split (f g : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    (∑ u, rowConditional f ρ (cell s g u)) ≤ rowConditional f ρ s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [rowConditional,cell]
  have conc := QIT.State.conditionalEntropy_concave (Nonadditivity.SMUniformRows.ensemble (Nonadditivity.SMUniformRows.tagged f ρ) s hs g)
  rw [avg_ensemble] at conc
  let c (z : Finset X) := (toState (Nonadditivity.SMUniformRows.average (Nonadditivity.SMUniformRows.tagged f ρ) z)).conditionalEntropy
  change (∑ y, prob (fun _ => 1) s g y*c (cell s g y)) ≤ c s at conc
  have scale := mul_le_mul_of_nonneg_left conc (Nat.cast_nonneg (α:=ℝ) s.card)
  simp only [Finset.mul_sum,←mul_assoc,scale_prob s hs] at scale
  have z := mul_le_mul_of_nonneg_right scale (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  simpa only [Finset.sum_mul,mul_assoc,rowConditional,c] using z

end Nonadditivity.SMUniformRows

end

/-! Independent uniform queries on a finite support. A prefix contributes one
term for each answer cell, weighted by the number of surviving words. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical

variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}



theorem freshRow_mono (f : Fin q → X → Y) {a b : Finset X → ℝ} (h : a ≤ b) :
    freshRow f a ≤ freshRow f b := by
  intro s
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => sum_le_sum fun y _ => h _











end Nonadditivity.SMUniformRows

end

/-! Strong subadditivity on entire row transcripts, with the same physical
register Z at every position. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Finset PosteriorEntropy
open scoped Classical

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d] {q : ℕ}



private theorem conditional_drop (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    rowConditional f ρ s = Nonadditivity.SMUniformRows.conditionalWord ρ s - ∑ y, Nonadditivity.SMUniformRows.conditionalWord ρ (cell s f y) := by
  rw [rowConditional_eq]
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [Nonadditivity.SMUniformRows.conditionalWord,weightedEntropy,TreeBudget.mass,fiberInformation,cell]
  have h : 0 < TreeBudget.mass (fun _ => (1:ℝ)) s := by
    simpa [TreeBudget.mass] using hs.card_pos
  have hc := entropy_chain (fun _ => 1) s f h
  have count : TreeBudget.mass (fun _ => (1:ℝ)) s = s.card := by simp [TreeBudget.mass]
  rw [count] at hc
  simp only [Nonadditivity.SMUniformRows.conditionalWord,Finset.sum_sub_distrib]
  linarith only [hc]



private theorem mean_drop (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d) :
    freshRow f (Nonadditivity.SMUniformRows.conditionalWord ρ) = Nonadditivity.SMUniformRows.conditionalWord ρ - Nonadditivity.SMUniformRows.meanConditional f ρ := by
  ext s
  change (∑ i,∑ y,Nonadditivity.SMUniformRows.conditionalWord ρ (cell s (f i) y)) / q =
    Nonadditivity.SMUniformRows.conditionalWord ρ s - (∑ i, rowConditional (f i) ρ s)/q
  simp only [conditional_drop,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_div]
  field_simp [show (q:ℝ)≠0 by exact_mod_cast hq.ne']
  ring

private theorem mean_ssa (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d) :
    freshRow f (Nonadditivity.SMUniformRows.meanConditional f ρ) ≤ Nonadditivity.SMUniformRows.meanConditional f ρ := by
  intro s
  change (∑ i,∑ y,(∑ k,rowConditional (f k) ρ (cell s (f i) y))/q) /q ≤ (∑ k,rowConditional (f k) ρ s)/q
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← Finset.sum_div]
  apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
  calc
    _ ≤ ∑ _ : Fin q, ∑ k,rowConditional (f k) ρ s := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun k _ => conditional_split (f k) (f i) ρ s
    _ = _ := by simp [mul_comm]





end Nonadditivity.SMUniformRows

end

/-! Strong subadditivity on entire row transcripts, with the same physical
register Z at every position. -/

open Nonadditivity
open Nonadditivity.SMUniformRows
open Entropy Finset PosteriorEntropy
open scoped Classical

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d] {q : ℕ}

theorem solution (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d)
    (s : Finset X) (ℓ : ℕ) :
    (∑ r : Fin ℓ → Fin q, rowConditional (fun x j => f (r j) x) ρ s)/(q:ℝ)^ℓ ≤
      (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/q) := by
  let P := Nonadditivity.SMUniformRows.conditionalWord ρ
  let C := Nonadditivity.SMUniformRows.meanConditional f ρ
  have ssa : freshRow f C ≤ C := mean_ssa f hq ρ
  have monotone (j : ℕ) : (freshRow f ^ j) C ≤ C := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [pow_succ']; exact (freshRow_mono f ih).trans ssa
  have telescope (j : ℕ) : P s - (freshRow f ^ j) P s ≤ (j:ℝ)*C s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply,show freshRow f P = P-C from mean_drop f hq ρ,
        map_sub,Pi.sub_apply,Nat.cast_succ,add_mul,one_mul]
      linarith only [ih,monotone j s]
  have fibers (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) :
      cell s (fun x j => f (r j) x) a = transcriptFiber f s r a := by
    ext x
    simp only [cell,transcriptFiber,Finset.mem_filter,funext_iff]
  have total : (∑ r : Fin ℓ → Fin q,rowConditional (fun x j => f (r j) x) ρ s) =
      ∑ r : Fin ℓ → Fin q,(P s - ∑ a,P (transcriptFiber f s r a)) := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [conditional_drop,fibers,P]
  rw [total,Finset.sum_sub_distrib,sub_div, ← freshRow_transcripts]
  simpa [hq.ne',Fintype.card_fun,P,C] using telescope ℓ
