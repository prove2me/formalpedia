-- Prove2me | solution 1 for QIT.State.conditionalEntropy_concave
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:23.896788+00:00
-- url     : https://prove2.me/submissions/49396e78-96bb-4198-b207-847ade02234f

import Definitions.hex_ee.hex_44.Def_QIT_Information_Entropy_ConditionalEntropyConcavity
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
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_ee.hex_1b.Thm_QIT_State_condMutualInfo_nonneg
import Theorems.hex_ca.hex_fd.Thm_QIT_State_cqState_reindex_prodComm_matrix
import Theorems.hex_8d.hex_f8.Thm_QIT_State_vonNeumann_eq_shannon_add_average_of_blockDiagonal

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







end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Strong subadditivity of quantum entropy

This module proves finite-dimensional strong subadditivity in the conditional
mutual information form [KhatriWilde2024Principles, Chapters/entropies.tex:705-711].
-/

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

















private theorem marginalAB_reindex_abcToAcbEquiv
    (ρ : State (Prod (Prod a b) c)) :
    (ρ.reindex (QIT.State.abcToAcbEquiv a b c)).marginalAB = ρ.marginalAC := by
  apply State.ext
  ext ac ac'
  simp [State.marginalAB, State.marginalA, State.marginalAC, State.reindex,
    QIT.State.abcToAcbEquiv, QIT.partialTraceB]

private theorem marginalBC_reindex_abcToAcbEquiv
    (ρ : State (Prod (Prod a b) c)) :
    (ρ.reindex (QIT.State.abcToAcbEquiv a b c)).marginalBC =
      ρ.marginalBC.reindex (Equiv.prodComm b c) := by
  apply State.ext
  ext cb cb'
  simp [State.marginalBC, State.reindex, QIT.State.abcToAcbEquiv, Equiv.prodComm]

private theorem marginalBOfABC_reindex_abcToAcbEquiv
    (ρ : State (Prod (Prod a b) c)) :
    (ρ.reindex (QIT.State.abcToAcbEquiv a b c)).marginalBOfABC = ρ.marginalB := by
  apply State.ext
  ext k k'
  simp [State.marginalBOfABC, State.marginalAB, State.marginalA, State.marginalB,
    State.reindex, QIT.State.abcToAcbEquiv, QIT.partialTraceA, QIT.partialTraceB,
    Fintype.sum_prod_type]

/-- Strong subadditivity in the source convention:
`I(A;B|C)_ρ` is nonnegative for every finite-dimensional tripartite state. -/
theorem condMutualInfoABGivenC_nonneg (ρ : State (Prod (Prod a b) c)) :
    0 ≤ ρ.condMutualInfoABGivenC := by
  let ρacb : State (Prod (Prod a c) b) :=
    ρ.reindex (QIT.State.abcToAcbEquiv a b c)
  have h := State.condMutualInfo_nonneg (ρ := ρacb)
  rw [State.condMutualInfo_eq,
    State.marginalAB_reindex_abcToAcbEquiv,
    State.marginalBC_reindex_abcToAcbEquiv,
    State.marginalBOfABC_reindex_abcToAcbEquiv,
    State.vonNeumann_reindex] at h
  rw [State.condMutualInfoABGivenC_eq]
  simpa [ρacb, State.vonNeumann_reindex] using h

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
# Concavity of conditional entropy

This module proves the conditional-entropy concavity corollary from
KhatriWilde2024Principles, `Chapters/entropies.tex`, Corollary*
`cor-QEI:cond-entr-concave`, Eq. `eq:QEI:concavity-cond-ent`, lines 733-742.
The proof follows the source route: build the classical-quantum state
`ρ_XAB = Σ_x p_x |x⟩⟨x| ⊗ ρ^x_AB`, reindex it as an `A-X-B` tripartite state,
apply strong subadditivity as `I(A;X|B) ≥ 0`, and expand the two cq entropies.
-/

section

open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

namespace Ensemble

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]









end Ensemble

namespace State

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]







private theorem cqAXBState_marginalAC (E : Ensemble ι (Prod a b)) :
    (QIT.State.cqAXBState E).marginalAC = E.averageState := by
  apply State.ext
  ext ab ab'
  simp [QIT.State.cqAXBState, QIT.State.cqXABToAXBEquiv, State.marginalAC, State.reindex,
    Ensemble.cqState_matrix, Ensemble.averageState_matrix, Matrix.sum_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]

private theorem cqAXBState_marginalB (E : Ensemble ι (Prod a b)) :
    (QIT.State.cqAXBState E).marginalB = E.averageState.marginalB := by
  apply State.ext
  ext b₁ b₂
  simp [QIT.State.cqAXBState, QIT.State.cqXABToAXBEquiv, State.marginalB, State.reindex,
    Ensemble.cqState_matrix, Ensemble.averageState_matrix, Matrix.sum_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply,
    QIT.partialTraceA, Fintype.sum_prod_type]

private theorem cqAXBState_marginalBC_reindex (E : Ensemble ι (Prod a b)) :
    (QIT.State.cqAXBState E).marginalBC =
      E.marginalBipartiteB.cqState := by
  apply State.ext
  ext bx bx'
  rcases bx with ⟨x, b₁⟩
  rcases bx' with ⟨x', b₂⟩
  simp [QIT.State.cqAXBState, QIT.State.cqXABToAXBEquiv, State.marginalBC, State.reindex,
    Ensemble.cqState_matrix, Ensemble.marginalBipartiteB, State.marginalB,
    Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.single_apply, QIT.partialTraceA]
  by_cases h : x = x'
  · subst h
    simp [Finset.smul_sum]
  · have hzero : ∀ y : ι, ¬(y = x ∧ y = x') := by
      intro y hy
      exact h (hy.1.symm.trans hy.2)
    simp [hzero]

private theorem cqAXBState_vonNeumann (E : Ensemble ι (Prod a b)) :
    (QIT.State.cqAXBState E).vonNeumann = E.cqState.vonNeumann := by
  exact State.vonNeumann_reindex E.cqState (QIT.State.cqXABToAXBEquiv ι a b)



end State

namespace Ensemble

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]

















end Ensemble

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Concavity of conditional entropy

This module proves the conditional-entropy concavity corollary from
KhatriWilde2024Principles, `Chapters/entropies.tex`, Corollary*
`cor-QEI:cond-entr-concave`, Eq. `eq:QEI:concavity-cond-ent`, lines 733-742.
The proof follows the source route: build the classical-quantum state
`ρ_XAB = Σ_x p_x |x⟩⟨x| ⊗ ρ^x_AB`, reindex it as an `A-X-B` tripartite state,
apply strong subadditivity as `I(A;X|B) ≥ 0`, and expand the two cq entropies.
-/



open scoped ComplexOrder MatrixOrder NNReal

open QIT

universe u v w



namespace QIT.Ensemble

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]









end QIT.Ensemble

open QIT
open QIT.State

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

theorem solution (E : Ensemble ι (Prod a b)) :
    (E.averageState).conditionalEntropy ≥
      ∑ x, (E.probs x : ℝ) * (E.states x).conditionalEntropy := by
  let ρAXB : State (Prod (Prod a ι) b) := QIT.State.cqAXBState E
  have hssa := State.condMutualInfoABGivenC_nonneg (ρ := ρAXB)
  have hAC : ρAXB.marginalAC = E.averageState := by
    simpa [ρAXB] using cqAXBState_marginalAC (E := E)
  have hB : ρAXB.marginalB = E.averageState.marginalB := by
    simpa [ρAXB] using cqAXBState_marginalB (E := E)
  have hBC : ρAXB.marginalBC =
      E.marginalBipartiteB.cqState := by
    simpa [ρAXB] using cqAXBState_marginalBC_reindex (E := E)
  have hwhole : ρAXB.vonNeumann = E.cqState.vonNeumann := by
    simpa [ρAXB] using cqAXBState_vonNeumann (E := E)
  rw [State.condMutualInfoABGivenC_eq, hAC, hB, hBC, hwhole] at hssa
  rw [State.conditionalEntropy_eq]
  have hmain :
      0 ≤ E.averageState.vonNeumann -
          E.averageState.marginalB.vonNeumann -
          ∑ x, (E.probs x : ℝ) *
            ((E.states x).vonNeumann - (E.states x).marginalB.vonNeumann) := by
    rw [cqState_vonNeumann E.marginalBipartiteB, cqState_vonNeumann E] at hssa
    simp [Ensemble.marginalBipartiteB] at hssa
    simp [mul_sub, Finset.sum_sub_distrib]
    ring_nf at hssa ⊢
    linarith
  have hsum :
      (∑ x, (E.probs x : ℝ) * (E.states x).conditionalEntropy) =
        ∑ x, (E.probs x : ℝ) *
          ((E.states x).vonNeumann - (E.states x).marginalB.vonNeumann) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [State.conditionalEntropy_eq]
  linarith
