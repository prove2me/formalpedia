-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.ordered_rate_le_good_input
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:07.987823+00:00
-- url     : https://prove2.me/submissions/973b906d-1dc0-428b-9981-4d14e9e3ed34

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a9.hex_ac.Def_CapacityGap_CatalogueSharpInputPenalty
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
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
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_f2.hex_e5.Thm_Nonadditivity_DeterministicCatalogue_tensor_holevoBits_le_good_add_two_log_card
import Theorems.hex_25.hex_eb.Thm_Nonadditivity_Operational_paired_power_holevoBits
import Theorems.hex_df.hex_64.Thm_QIT_Ensemble_partialTraceB_cqState
import Theorems.hex_ca.hex_fd.Thm_QIT_State_cqState_reindex_prodComm_matrix
import Theorems.hex_86.hex_3e.Thm_QIT_State_prodMarginalsSupportTraceLogTerm_eq_neg_marginal_vonNeumann_sum
import Theorems.hex_1c.hex_69.Thm_QIT_State_relativeEntropyPSDReferenceTraceLogE_prod_marginals_eq_mutualInformation_of_trace_term
import Theorems.hex_8d.hex_f8.Thm_QIT_State_vonNeumann_eq_shannon_add_average_of_blockDiagonal
import Theorems.hex_ad.hex_d9.Thm_QIT_eigenvalueMultiset_diagonal_ofReal
import Theorems.hex_e9.hex_99.Thm_QIT_mutualInformation_dataProcessing_local_channels_ge_of_traceLog_bridge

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
# Channels

Finite-dimensional channels are complex-linear matrix maps equipped with
Choi-positive complete positivity and trace preservation data. Tensor products
of channels model parallel channel uses [HolevoGiovannetti2012QuantumChannels,
arxive.tex:965-974,1986-1993].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



namespace Channel



variable {c : Type w}
variable [Fintype c] [DecidableEq c]







































variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]





/-- The product channel acts componentwise on Kronecker products of matrices. -/
theorem prod_map_kronecker (Phi : Channel a b) (Psi : Channel c d)
    (X : CMatrix a) (Y : CMatrix c) :
    (prod Phi Psi).map (Matrix.kronecker X Y) =
      Matrix.kronecker (Phi.map X) (Psi.map Y) :=
  MatrixMap.kron_apply_kronecker Phi.map Psi.map X Y







end Channel

namespace State

variable {c : Type w} [Fintype c] [DecidableEq c]







end State

namespace Channel

variable (Phi : Channel a b)







end Channel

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

@[expose] public section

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

@[expose] public section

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





/-- **Diagonal-state entropy bridge.** If a state's matrix is the real
diagonal matrix `Matrix.diagonal (fun i => (p i : ℂ))`, then its von Neumann
entropy equals the Shannon entropy of the diagonal distribution:
`S(ρ) = -∑ i, xlog2 (p i)`.

The spectrum of a real diagonal matrix is its diagonal entries (with
multiplicity) via `eigenvalueMultiset_diagonal_ofReal`; `eigenvalueMultiset_eq_of_eq`
transports that statement across the propositional equality `ρ.matrix = …`,
and `vonNeumann_eq_neg_sum_eigenvalueMultiset` turns the entropy into a
multiset sum. This is the bridge used by the maximally-correlated and
classical-quantum mutual-information computations. -/
lemma vonNeumann_eq_neg_sum_xlog2_of_diagonal
    (ρ : State a) (p : a → ℝ)
    (hρ : ρ.matrix = Matrix.diagonal fun i => (p i : ℂ)) :
    vonNeumann ρ = -(∑ i, xlog2 (p i)) := by
  have hD : (Matrix.diagonal fun i => (p i : ℂ)).IsHermitian := hρ ▸ ρ.pos.isHermitian
  have hSpec : eigenvalueMultiset ρ.pos.isHermitian = Multiset.map p Finset.univ.val := by
    rw [eigenvalueMultiset_eq_of_eq hρ ρ.pos.isHermitian hD,
      eigenvalueMultiset_diagonal_ofReal p hD]
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset, hSpec]
  simp only [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-! ### `xlog2` of a product of nonneg reals

Multiplying by `Real.log 2 ≠ 0` eliminates the `if x = 0` branch in `xlog2`
and lets us use `Real.log_mul`, the cleanest way to split `xlog2 (x * y)`.
The `0 log 0 := 0` convention holds because `Real.log 0 = 0` and so
`0 * log 0 = 0`, removing the need for case analysis on zero eigenvalues. -/





/-! ### The Kronecker-pair multiset-sum identity (single recursion step) -/









/-! ### Entropy of classical-quantum states -/

/-- The classical-register marginal of a cq state has Shannon entropy:
`S(ω_X) = -Σ_x xlog₂ p_x` (the base-2 Shannon entropy of the ensemble's
distribution). -/
theorem cqState_marginalA_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState.marginalA = -(∑ x, xlog2 ((E.probs x : ℝ))) := by
  have hρ : E.cqState.marginalA.matrix =
      Matrix.diagonal fun x => ((E.probs x : ℝ) : ℂ) := by
    rw [State.marginalA_matrix, Ensemble.partialTraceB_cqState]
  rw [State.vonNeumann_eq_neg_sum_xlog2_of_diagonal E.cqState.marginalA
      (fun x => (E.probs x : ℝ)) hρ]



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

/-- Top-level alias for the classical-register entropy of a cq state. -/
theorem cqState_marginalA_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState.marginalA = -(∑ x, xlog2 ((E.probs x : ℝ))) :=
  State.cqState_marginalA_vonNeumann E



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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Mutual information data processing

This module develops the local-channel rewrite layer needed for the
Khatri--Wilde quantum mutual information data-processing statement
[KhatriWilde2024Principles, Chapters/entropies.tex:1081-1130].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y z

noncomputable section

namespace Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]







end Matrix

namespace Channel

variable {α : Type u} [Fintype α] [DecidableEq α]



end Channel

namespace State

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]













/-- State-state trace-log relative entropy against the product of the marginals
is mutual information, assuming the product-reference trace term identity. -/
theorem relativeEntropy_prod_marginals_eq_mutualInformation_of_trace_term
    (ρ : State (Prod a b))
    (hTrace :
      ρ.prodMarginalsSupportTraceLogTerm =
        -(ρ.marginalA.vonNeumann + ρ.marginalB.vonNeumann)) :
    ρ.relativeEntropy (ρ.marginalA.prod ρ.marginalB) =
      (mutualInformation ρ : EReal) := by
  simpa [relativeEntropy] using
    relativeEntropyPSDReferenceTraceLogE_prod_marginals_eq_mutualInformation_of_trace_term
      ρ hTrace





/-- State-state relative entropy against the product of the marginals is mutual
information. -/
theorem relativeEntropy_prod_marginals_eq_mutualInformation
    (ρ : State (Prod a b)) :
    ρ.relativeEntropy (ρ.marginalA.prod ρ.marginalB) =
      (mutualInformation ρ : EReal) :=
  relativeEntropy_prod_marginals_eq_mutualInformation_of_trace_term
    ρ (prodMarginalsSupportTraceLogTerm_eq_neg_marginal_vonNeumann_sum ρ)







end State



/-- Quantum mutual information is monotone under local channels:
`I(A;B)_ρ ≥ I(A';B')_(Φ ⊗ Ψ)(ρ)`. -/
theorem mutualInformation_dataProcessing_local_channels_ge
    {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State (Prod a b)) (Φ : Channel a c) (Ψ : Channel b d) :
    mutualInformation ρ ≥ mutualInformation ((Φ.prod Ψ).applyState ρ) := by
  exact
    mutualInformation_dataProcessing_local_channels_ge_of_traceLog_bridge ρ Φ Ψ
      (State.relativeEntropy_prod_marginals_eq_mutualInformation ρ)
      (State.relativeEntropy_prod_marginals_eq_mutualInformation
        ((Φ.prod Ψ).applyState ρ))

end

end QIT

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-!
# Regularized Holevo supremum of actual tensor powers

`positiveTensorPower T n` is the actual Kraus tensor power with `n+1` uses.
Its first two powers are literally `T` and `T.tensor T`; no basis invariance
or assumed tensor-product information law is needed to identify them.
The supremum contains every positive integer number of uses, not a subsequence.

This is a regularized Holevo supremum. No operational coding theorem or
identification with operational classical capacity is asserted here.
-/

noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.ActualConsequences
open scoped Matrix ComplexOrder BigOperators

universe u









theorem positiveTensorIndex_card (ι : Type u) [Fintype ι] (n : ℕ) :
    Fintype.card (PositiveTensorIndex ι n) = Fintype.card ι ^ (n + 1) := by
  induction n with
  | zero =>
    change Fintype.card ι = Fintype.card ι ^ 1
    rw [pow_one]
  | succ n ih =>
    change Fintype.card (PositiveTensorIndex ι n × ι) = _
    rw [Fintype.card_prod, ih]
    exact (pow_succ _ _).symm















end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo























end Nonadditivity.ActualConsequences.FiniteQuantumChannel

namespace Nonadditivity.ActualConsequences

open Filter Topology











end Nonadditivity.ActualConsequences

end


/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators



open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

















open RegularizedHolevo

/-- In a positive tensor power, the exceptional penalty per use is independent
of the blocklength and of entanglement across repetitions. -/
theorem normalized_tensor_le_good_add_two_log_card
    [Nonempty A] [Nonempty B] [Nonempty E] [Nonempty G]
    (T : KrausChannel A E K) (S : KrausChannel B G H) (n : ℕ) :
    normalizedPowerHolevo (T.tensor S) n ≤ normalizedPowerHolevo S n +
      2 * QIT.log2 (Fintype.card E) := by
  have h := tensor_holevoBits_le_good_add_two_log_card (positiveTensorPower T n)
    (positiveTensorPower S n)
  rw [positiveTensorIndex_card] at h
  simp only [QIT.log2, Nat.cast_pow, Real.log_pow] at h ⊢
  unfold normalizedPowerHolevo
  rw [Operational.paired_power_holevoBits, div_le_iff₀ (by positivity)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  convert h using 1
  ring

end Nonadditivity.DeterministicCatalogue

end

/-! Splitting the deterministic product into good and exceptional factors for
analysis. The order and membership of the original catalogue are arbitrary. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo



namespace Relabel







private def groupLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel (tensorChannel A B) C) :=
  ⟨(Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm,
    fun _ _ _ => (mul_assoc _ _ _).symm⟩

private def swapFirstTwo (α β γ : Type) : α × β × γ ≃ β × α × γ where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel B (tensorChannel A C)) :=
  ⟨swapFirstTwo _ _ _, swapFirstTwo _ _ _, swapFirstTwo _ _ _,
    fun _ _ _ => mul_left_comm _ _ _⟩

private def unitSplit :
    Relabel (channelProduct []) (tensorChannel (channelProduct []) (channelProduct [])) where
  i := (Equiv.uniqueProd Unit Unit).symm
  o := (Equiv.uniqueProd Unit Unit).symm
  k := (Equiv.uniqueProd Unit Unit).symm
  entries u a b := by
    cases u; cases a; cases b
    change (1 : ℂ) = 1 * 1
    simp









end Relabel

private def partitionProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Relabel (channelProduct (xs.map f))
      (tensorChannel (channelProduct ((xs.filter bad).map f))
        (channelProduct ((xs.filter (fun x => !bad x)).map f)))
  | [] => Relabel.unitSplit
  | x :: xs => by
    let B := channelProduct ((xs.filter bad).map f)
    let G := channelProduct ((xs.filter (fun y => !bad y)).map f)
    let e := (Nonadditivity.DeterministicCatalogue.Relabel.refl (f x)).prod (partitionProduct f bad xs)
    cases h : bad x with
    | false => simpa only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using e.trans (Relabel.swapLeft (f x) B G)
    | true => simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using e.trans (Relabel.groupLeft (f x) B G)

/-- The discarded factors may be interleaved arbitrarily with good ones,
and the input may be entangled over all factors and all repeated uses. -/
theorem ordered_rate_le_good {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Output) := by
  rw [(partitionProduct f bad xs).normalized_eq n]
  exact normalized_tensor_le_good_add_two_log_card _ _ n

end Nonadditivity.DeterministicCatalogue

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# cq states under local quantum channels

Small reusable matrix identities for applying a quantum channel to the
quantum register of a classical-quantum state.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

/-- Applying a right-local channel to a cq state applies the channel to each
quantum block. -/
theorem applyState_id_prod_cqState_matrix
    {ι : Type u} {c : Type v} {d : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (E : Ensemble ι c) (D : Channel c d) :
    (((Channel.idChannel ι).prod D).applyState E.cqState).matrix =
      ∑ i : ι, (E.probs i : ℂ) •
        Matrix.kronecker (Matrix.single i i (1 : ℂ)) (D.applyState (E.states i)).matrix := by
  change MatrixMap.kron (Channel.idChannel ι).map D.map E.cqState.matrix = _
  rw [Ensemble.cqState_matrix]
  change MatrixMap.kron (Channel.idChannel ι).map D.map
      (∑ i : ι, (E.probs i : ℂ) •
        Matrix.kronecker (Matrix.single i i (1 : ℂ)) (E.states i).matrix) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul, MatrixMap.kron_apply_kronecker]
  simp [Channel.applyState, Channel.idChannel, MatrixMap.ofKraus]



end

end QIT

end

/-! The exceptional factors can be retained as noiseless inputs during the
entropy estimate and processed afterwards. This charges only their input
dimensions, including when the encoded states entangle all the factors. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open ActualConsequences Channels Entropy StateEnsembles Operational RegularizedHolevo
open scoped BigOperators NNReal Kronecker





private def Processing.tensor {T S U V : FiniteQuantumChannel}
    (a : Nonadditivity.DeterministicCatalogue.Processing T S) (b : Nonadditivity.DeterministicCatalogue.Processing U V) :
    Nonadditivity.DeterministicCatalogue.Processing (tensorChannel T U) (tensorChannel S V) where
  before := a.before.prod b.before
  after := a.after.prod b.after
  applies := by
    change ∀ X : Matrix (T.Input × U.Input) (T.Input × U.Input) ℂ,
      (T.channel.tensor U.channel).map X = (a.after.prod b.after).map
        ((S.channel.tensor V.channel).map ((a.before.prod b.before).map X))
    intro X
    induction X using Matrix.induction_on' with
    | h_zero =>
      simp only [KrausChannel.map_zero, map_zero]
    | h_add X Y hX hY =>
      simp only [KrausChannel.map_add, map_add, hX, hY]
    | h_std_basis i j x =>
      obtain ⟨i, k⟩ := i
      obtain ⟨j, l⟩ := j
      have single : Matrix.single (i,k) (j,l) x = Matrix.kronecker
          (Matrix.single i j x) (Matrix.single k l (1 : ℂ)) := by
        simp only [Matrix.kronecker, Matrix.single_kronecker_single, mul_one]
      rw [single, QIT.Channel.prod_map_kronecker]
      erw [KrausChannel.tensor_map T.channel U.channel, KrausChannel.tensor_map S.channel V.channel]
      let M := Matrix.single i j x
      let N := Matrix.single k l (1 : ℂ)
      change Matrix.kronecker (T.channel.map M) (U.channel.map N) =
        (a.after.prod b.after).map (Matrix.kronecker
          (S.channel.map (a.before.map M)) (V.channel.map (b.before.map N)))
      rw [QIT.Channel.prod_map_kronecker, a.applies M, b.applies N]

private def Processing.power {T S : FiniteQuantumChannel} (h : Nonadditivity.DeterministicCatalogue.Processing T S) :
    (n : ℕ) → Nonadditivity.DeterministicCatalogue.Processing (blockChannel T n) (blockChannel S n)
  | 0 => h
  | n + 1 => (h.power n).tensor h



private theorem qEnsemble_information {o : Type*} [Fintype o] [DecidableEq o]
    {states : Set (DensityMatrix o)} (e : Ensemble states) :
    (Nonadditivity.DeterministicCatalogue.qEnsemble e).holevoInformation * Real.log 2 = e.information := by
  have avg : (Nonadditivity.DeterministicCatalogue.qEnsemble e).averageState = FlagEntropy.toState e.average := by
    apply QIT.State.ext
    rfl
  rw [QIT.Ensemble.holevoInformation_def, sub_mul, avg, FlagEntropy.toState_entropy,
    Finset.sum_mul, Ensemble.information]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change e.weight i * (FlagEntropy.toState (e.state i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private theorem cq_chi {ι o : Type*} [Fintype ι] [DecidableEq ι] [Fintype o]
    [DecidableEq o] (e : QIT.Ensemble ι o) :
    QIT.mutualInformation e.cqState = e.holevoInformation := by
  unfold QIT.mutualInformation QIT.Ensemble.holevoInformation
  rw [QIT.cqState_marginalA_vonNeumann, QIT.Ensemble.cqState_marginalB_eq_averageState,
    QIT.cqState_vonNeumann]
  ring

private theorem Processing.chi_le {T S : FiniteQuantumChannel} (h : Nonadditivity.DeterministicCatalogue.Processing T S) :
    T.chi ≤ S.chi := by
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  apply csSup_le
  · obtain ⟨ρ, hρ⟩ := T.channel.outputs_nonempty
    exact ⟨_, singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  choose input hi using e.state_mem
  let lift (i : Fin e.size) : DensityMatrix S.Input :=
    let σ := h.before.applyState (FlagEntropy.toState (input i))
    ⟨σ.matrix, σ.pos, σ.trace_eq_one⟩
  let g : Ensemble S.channel.outputs :=
    ⟨e.size, e.weight, e.weight_nonneg, e.weight_sum, fun i => S.channel.output (lift i),
      fun i => ⟨lift i, rfl⟩⟩
  have cq : (((QIT.Channel.idChannel (Fin e.size)).prod h.after).applyState
      (Nonadditivity.DeterministicCatalogue.qEnsemble g).cqState) = (Nonadditivity.DeterministicCatalogue.qEnsemble e).cqState := by
    apply QIT.State.ext
    rw [QIT.applyState_id_prod_cqState_matrix, QIT.Ensemble.cqState_matrix]
    apply Finset.sum_congr rfl
    intro i _
    change _ • Matrix.kronecker _ (h.after.map (S.channel.map
      (h.before.map (input i).matrix))) = _ • Matrix.kronecker _ (e.state i).matrix
    rw [← h.applies, ← hi i]
    rfl
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge (Nonadditivity.DeterministicCatalogue.qEnsemble g).cqState
    (QIT.Channel.idChannel (Fin e.size)) h.after
  rw [cq, cq_chi, cq_chi] at dpi
  have vendor := mul_le_mul_of_nonneg_right dpi (Real.log_pos one_lt_two).le
  rw [qEnsemble_information, qEnsemble_information] at vendor
  exact vendor.trans (le_csSup (information_bddAbove S.channel.outputs) ⟨g, rfl⟩)

private theorem id_map {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    (QIT.Channel.idChannel d).map X = X := by
  simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]

private def Processing.refl (T : FiniteQuantumChannel) : Nonadditivity.DeterministicCatalogue.Processing T T :=
  ⟨QIT.Channel.idChannel _, QIT.Channel.idChannel _, fun _ => by rw [id_map, id_map]⟩





private def simulateRetained (T : FiniteQuantumChannel) :
    (bad : Bool) → Nonadditivity.DeterministicCatalogue.Processing T (Nonadditivity.DeterministicCatalogue.retainInput T bad)
  | false => Processing.refl T
  | true => by
    change Nonadditivity.DeterministicCatalogue.Processing T (Nonadditivity.DeterministicCatalogue.inputIdentity T)
    refine ⟨QIT.Channel.idChannel _, Nonadditivity.DeterministicCatalogue.qChannel T, fun X => ?_⟩
    change T.channel.map X = T.channel.map ((KrausChannel.identity (ι := T.Input)).map
      ((QIT.Channel.idChannel T.Input).map X))
    rw [id_map X, KrausChannel.identity_map]

private def simulateProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Nonadditivity.DeterministicCatalogue.Processing (channelProduct (xs.map f))
      (channelProduct (xs.map (fun x => Nonadditivity.DeterministicCatalogue.retainInput (f x) (bad x))))
  | [] => Processing.refl _
  | x :: xs => (simulateRetained (f x) (bad x)).tensor (simulateProduct f bad xs)

private theorem identity_output_card (xs : List FiniteQuantumChannel) :
    Fintype.card (channelProduct (xs.map Nonadditivity.DeterministicCatalogue.inputIdentity)).Output =
      Fintype.card (channelProduct xs).Input := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Fintype.card (x.Input × (channelProduct (xs.map Nonadditivity.DeterministicCatalogue.inputIdentity)).Output) =
      Fintype.card (x.Input × (channelProduct xs).Input)
    simp only [Fintype.card_prod, ih]





end Nonadditivity.DeterministicCatalogue

end

/-! The exceptional factors can be retained as noiseless inputs during the
entropy estimate and processed afterwards. This charges only their input
dimensions, including when the encoded states entangle all the factors. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

open ActualConsequences Channels Entropy StateEnsembles Operational RegularizedHolevo
open scoped BigOperators NNReal Kronecker

theorem solution {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Input) := by
  let f' := fun x => Nonadditivity.DeterministicCatalogue.retainInput (f x) (bad x)
  have pre : normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct (xs.map f')).channel n :=
    div_le_div_of_nonneg_right (((simulateProduct f bad xs).power n).chi_le) (by positivity)
  have keep : (xs.filter (fun x => !bad x)).map f' = (xs.filter (fun x => !bad x)).map f := by
    apply List.map_congr_left
    intro x hx
    have inactive := (List.mem_filter.mp hx).2
    cases h : bad x <;> simp_all [f', Nonadditivity.DeterministicCatalogue.retainInput]
  have exc : (xs.filter bad).map f' = ((xs.filter bad).map f).map Nonadditivity.DeterministicCatalogue.inputIdentity := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [f', Nonadditivity.DeterministicCatalogue.retainInput, (List.mem_filter.mp hx).2]
  have bound := ordered_rate_le_good xs f' bad n
  rw [keep, exc, identity_output_card] at bound
  exact pre.trans bound
