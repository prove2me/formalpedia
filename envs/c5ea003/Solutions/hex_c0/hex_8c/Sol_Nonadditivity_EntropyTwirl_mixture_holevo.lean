-- Prove2me | solution 1 for Nonadditivity.EntropyTwirl.mixture_holevo
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:10.16101+00:00
-- url     : https://prove2.me/submissions/b64766d6-8ad5-435c-886d-3bb1cc90afe4

import Definitions.hex_bf.hex_dc.Def_CapacityGap_EntropyTwirl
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
import Mathlib.Data.Matrix.Basic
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
import Theorems.hex_e6.hex_42.Thm_QIT_State_conditionalEntropy_concave
import Theorems.hex_ca.hex_fd.Thm_QIT_State_cqState_reindex_prodComm_matrix
import Theorems.hex_8d.hex_f8.Thm_QIT_State_vonNeumann_eq_shannon_add_average_of_blockDiagonal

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

/-! Strong subadditivity applied to two independent commuting random-unitary erasures. -/

open Nonadditivity
open Nonadditivity.EntropyTwirl
open Entropy Channels QIT
open FlagEntropy (toState toState_entropy)
open scoped Matrix ComplexOrder NNReal
variable {d I J : Type*} [Fintype d] [DecidableEq d]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem solution (p : I → ℝ≥0) (hp : ∑ i, p i = 1)
    (q : J → ℝ≥0) (hq : ∑ j, q j = 1) (s : J → I → QIT.State d) :
    (Nonadditivity.EntropyTwirl.family p hp (fun i => (Nonadditivity.EntropyTwirl.family q hq (fun j => s j i)).averageState)).holevoInformation ≤
    ∑ j, (q j : ℝ) * (Nonadditivity.EntropyTwirl.family p hp (s j)).holevoInformation := by
  classical
  let E (j : J) := Nonadditivity.EntropyTwirl.family p hp (s j)
  let M := Nonadditivity.EntropyTwirl.family p hp (fun i => (Nonadditivity.EntropyTwirl.family q hq (fun j => s j i)).averageState)
  let C := Nonadditivity.EntropyTwirl.family q hq (fun j => (E j).cqState)
  have havg : C.averageState = M.cqState := by
    apply QIT.State.ext
    ext ⟨i,a⟩ ⟨k,b⟩ : 1
    simp only [C, M, E, QIT.Ensemble.averageState_matrix, QIT.Ensemble.cqState_matrix,
      Nonadditivity.EntropyTwirl.family, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      NNReal.smul_def, Complex.real_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  let H : ℝ := -(∑ i, QIT.xlog2 (p i))
  have cond (a : I → QIT.State d) : (Nonadditivity.EntropyTwirl.family p hp a).cqState.conditionalEntropy =
      H - (Nonadditivity.EntropyTwirl.family p hp a).holevoInformation := by
    rw [QIT.State.conditionalEntropy_eq, QIT.Ensemble.cqState_marginalB_eq_averageState,
      QIT.cqState_vonNeumann, QIT.Ensemble.holevoInformation_def]
    dsimp [H, Nonadditivity.EntropyTwirl.family]
    ring
  have conc := QIT.State.conditionalEntropy_concave C
  rw [havg] at conc
  change (∑ j, (q j : ℝ) * (E j).cqState.conditionalEntropy) ≤ M.cqState.conditionalEntropy at conc
  simp only [E, M, cond, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at conc
  have hq' : (∑ j, (q j : ℝ)) = 1 := by exact_mod_cast hq
  rw [hq', one_mul] at conc
  linarith only [conc]
