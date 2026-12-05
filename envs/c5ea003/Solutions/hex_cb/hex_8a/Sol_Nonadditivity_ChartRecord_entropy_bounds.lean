-- Prove2me | solution 1 for Nonadditivity.ChartRecord.entropy_bounds
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:06.959645+00:00
-- url     : https://prove2.me/submissions/de37fb8b-ea54-4672-afa0-74fa7da38833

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
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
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
import Theorems.hex_5a.hex_d8.Thm_Nonadditivity_ChartFourier_characters
import Theorems.hex_6b.hex_c5.Thm_Nonadditivity_ChartFourier_sqrt_expansion
import Theorems.hex_a3.hex_27.Thm_Nonadditivity_ChartRecord_full_retained
import Theorems.hex_69.hex_b9.Thm_Nonadditivity_FourierRecord_marginals_from_expansion
import Theorems.hex_ab.hex_fa.Thm_Nonadditivity_FourierRecord_physical_word_gain
import Theorems.hex_7b.hex_ee.Thm_Nonadditivity_FourierRecord_weighted_ket
import Theorems.hex_b5.hex_79.Thm_Nonadditivity_ResidualTwirl_twirl_mem
import Theorems.hex_86.hex_3e.Thm_QIT_State_prodMarginalsSupportTraceLogTerm_eq_neg_marginal_vonNeumann_sum
import Theorems.hex_1c.hex_69.Thm_QIT_State_relativeEntropyPSDReferenceTraceLogE_prod_marginals_eq_mutualInformation_of_trace_term
import Theorems.hex_10.hex_a8.Thm_QIT_State_vonNeumann_le_log_card
import Theorems.hex_de.hex_5d.Thm_QIT_State_vonNeumann_nonneg
import Theorems.hex_e9.hex_99.Thm_QIT_mutualInformation_dataProcessing_local_channels_ge_of_traceLog_bridge

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
































theorem root_eq_cfc (a : DensityMatrix d) : root a = CFC.sqrt a.matrix := by
  have h := CFC.sqrt_mul_self (root a) (root_psd a).nonneg
  rw [root_sq] at h
  exact h.symm















end Nonadditivity.Affinity

end

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/
noncomputable section
namespace Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

















omit [Fintype V] in
theorem component_character (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    (y w : V) (C : Matrix M M ℂ) :
    ((1:Matrix M M ℂ) ⊗ₖ X.W y) * (C ⊗ₖ X.W w) * ((1:Matrix M M ℂ) ⊗ₖ X.W y)ᴴ =
      ZMod.stdAddChar (B y w) • (C ⊗ₖ X.W w) := by
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    conjugate B X ha h₂,Matrix.kronecker_smul]
  simp



end Nonadditivity.ChartFourier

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







































variable {b : Type v} [Fintype b] [DecidableEq b]







variable {c : Type w} [Fintype c] [DecidableEq c]













/-- The von Neumann entropy of a one-dimensional (`PUnit`) state is zero. -/
theorem vonNeumann_punit_eq_zero (ρ : State PUnit.{u + 1}) :
    ρ.vonNeumann = 0 := by
  exact le_antisymm (by simpa [log2] using vonNeumann_le_log_card ρ) (vonNeumann_nonneg ρ)

end State



namespace State

/-- The quantum mutual information of a `PUnit × PUnit` state is zero. -/
theorem mutualInformation_punit_punit_eq_zero
    (ρ : State (Prod PUnit.{u + 1} PUnit.{v + 1})) :
    QIT.mutualInformation ρ = 0 := by
  have hA : ρ.marginalA.vonNeumann = 0 := vonNeumann_punit_eq_zero ρ.marginalA
  have hB : ρ.marginalB.vonNeumann = 0 := vonNeumann_punit_eq_zero ρ.marginalB
  have hAB : ρ.vonNeumann = 0 := by
    exact le_antisymm (by simpa [log2] using vonNeumann_le_log_card ρ) (vonNeumann_nonneg ρ)
  simp [QIT.mutualInformation, hA, hB, hAB]

end State

end

end QIT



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

section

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

/-! The two entropy inequalities used with the Fourier coefficient register.
The purification orbit and the coefficient ensemble share their average
density matrix. The words need not be independent. -/
noncomputable section
namespace Nonadditivity.RecordEntropy
open QIT
variable {I W A B : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]





omit [DecidableEq W] in
/-- Twice the entropy of the memory bounds the information carried by any
ensemble whose two average marginals have that entropy. -/
theorem memory_upper (E : QIT.Ensemble W (A × B)) (S : ℝ)
    (left : E.averageState.marginalA.vonNeumann = S) (right : E.averageState.marginalB.vonNeumann = S) :
    E.holevoInformation ≤ 2*S := by
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge E.averageState
    (QIT.State.terminalMeasureChannel A) (QIT.State.terminalMeasureChannel B)
  rw [QIT.State.mutualInformation_punit_punit_eq_zero] at dpi
  change 0 ≤ E.averageState.marginalA.vonNeumann + E.averageState.marginalB.vonNeumann -
    E.averageState.vonNeumann at dpi
  rw [left,right] at dpi
  rw [QIT.Ensemble.holevoInformation_def]
  have pos := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (E.probs i).coe_nonneg
    (QIT.State.vonNeumann_nonneg (E.states i)))
  linarith only [dpi,pos]

end Nonadditivity.RecordEntropy

end

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/
noncomputable section
namespace Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]



















omit [DecidableEq W] in
theorem vector_average (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (vectorEnsemble v hv).averageState.matrix = ∑ w, QIT.rankOneMatrix (v w) := by
  rw [QIT.Ensemble.averageState_matrix]
  apply Finset.sum_congr rfl
  intro w _
  change (⟨mass (v w), mass_nonneg _⟩ : ℝ≥0) • (ket (v w)).matrix = _
  exact weighted_ket _

private theorem trB_sum {R A I : Type*} [Fintype R] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceB (∑ i, S i) = ∑ i, QIT.partialTraceB (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceB, Matrix.sum_apply]
  rw [Finset.sum_comm]
private theorem trA_sum {R A I : Type*} [Fintype A] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceA (∑ i, S i) = ∑ i, QIT.partialTraceA (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceA, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq M] [Nonempty M] in
theorem partial_left (C : Matrix M M ℂ) :
    QIT.partialTraceB (QIT.rankOneMatrix (Flagged.bellAmplitude C)) = C*Cᴴ := by
  ext i j : 1
  rfl

omit [DecidableEq M] [Nonempty M] in
theorem partial_right (C : Matrix M M ℂ) :
    QIT.partialTraceA (QIT.rankOneMatrix (Flagged.bellAmplitude C)) = (Cᴴ*C)ᵀ := by
  ext i j : 1
  change (∑ k, C k i * star (C k j)) = ∑ k, star (C k j) * C k i
  simp only [mul_comm]





omit [DecidableEq W] in
/-- The two average marginals of the classical Fourier word's two-copy
quantum memory are the density β and its entrywise conjugate. -/
theorem coefficient_marginals (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (hl : ∑ w, C w * (C w)ᴴ = β.matrix) (hr : ∑ w, (C w)ᴴ*C w = β.matrix) :
    let E := vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)
    E.averageState.marginalA = FlagEntropy.toState β ∧ E.averageState.marginalB = FlagEntropy.toState β.conjugate := by
  constructor
  · apply QIT.State.ext
    rw [QIT.State.marginalA_matrix, vector_average, trB_sum]
    simpa only [partial_left] using hl
  · apply QIT.State.ext
    rw [QIT.State.marginalB_matrix, vector_average, trA_sum]
    simpa only [partial_right, ← Matrix.transpose_sum] using congrArg Matrix.transpose hr

omit [DecidableEq W] in
/-- Actual Holevo information in nats of the normalized coefficient register
is bounded by twice the von Neumann entropy of the memory marginal. -/
theorem coefficient_information (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (hl : ∑ w, C w*(C w)ᴴ = β.matrix) (hr : ∑ w, (C w)ᴴ*C w = β.matrix) :
    (vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)).holevoInformation *
      Real.log 2 ≤ 2*β.vonNeumann := by
  let E := vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)
  obtain ⟨hA,hB⟩ := coefficient_marginals C β hl hr
  have eq : (FlagEntropy.toState β.conjugate).vonNeumann = (FlagEntropy.toState β).vonNeumann := by
    apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
    rw [FlagEntropy.toState_entropy, FlagEntropy.toState_entropy, DensityMatrix.conjugate_entropy]
  have hm := RecordEntropy.memory_upper E (FlagEntropy.toState β).vonNeumann
    (congrArg QIT.State.vonNeumann hA) ((congrArg QIT.State.vonNeumann hB).trans eq)
  simpa only [mul_assoc, FlagEntropy.toState_entropy] using mul_le_mul_of_nonneg_right hm (Real.log_pos one_lt_two).le

open scoped Kronecker







variable {I : Type*} [Fintype I] [Nonempty I]





























theorem memory_information_from_expansion {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → CMatrix M) (D : W → CMatrix R) (b : DensityMatrix (M×R))
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b) :
    ∃ hv : ∑ w, mass (Flagged.bellAmplitude (C w)) = 1,
      (vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) hv).holevoInformation *
        Real.log 2 ≤ 2*(memory b).vonNeumann := by
  obtain ⟨hl,hr⟩ := marginals_from_expansion C D b hD hexp
  exact ⟨mass_sum C (memory b) hr, coefficient_information C (memory b) hl hr⟩

omit [Fintype W] in
/-- Convert the ordinary finite character orthogonality into the normalization
used by the genuine ensemble average. -/
theorem normalized_characters (χ : I → W → ℂ)
    (H : ∀ v w, ∑ y, χ y v*star (χ y w) = if v=w then (Fintype.card I:ℂ) else 0) (v w : W) :
    ∑ y, ((Fintype.card I : ℂ)⁻¹*χ y v*star (χ y w)) = if v=w then 1 else 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, H]
  split <;> simp [Fintype.card_ne_zero]



end Nonadditivity.FourierRecord

end

/-! Full residual Weyl averaging projects a matrix onto the supported Fourier algebra. -/
noncomputable section
namespace Nonadditivity.ResidualTwirl
open Finset CoreTensor ChartFourier
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (U : Submodule (ZMod p) V)











omit [FiniteDimensional (ZMod p) V] [Nonempty R] in
theorem twirl_positive {b : Matrix (M×R) (M×R) ℂ} (hb : b.PosSemidef) :
    (twirl B X U b).PosSemidef := by
  unfold twirl
  apply Matrix.nonneg_iff_posSemidef.mp
  apply smul_nonneg (by positivity)
  exact (Matrix.posSemidef_sum _ (fun y _ => hb.mul_mul_conjTranspose_same _)).nonneg

/-- The square root of the actual enlarged residual output has coefficients
only on its retained subspace. -/
theorem sqrt_twirl (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) {b : Matrix (M×R) (M×R) ℂ} (hb : b.PosSemidef) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt (twirl B X U b) =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) :=
  sqrt_expansion B X U (twirl_positive B X U hb) (twirl_mem B X U ha hn h₂ hd b)

end Nonadditivity.ResidualTwirl

end

/-! The physical Fourier ensemble for a retained Weyl subspace. -/
noncomputable section
namespace Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)







omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem retained_map (U : Submodule (ZMod p) V) (a : CMatrix (M×R)) :
    (retained B X ha U).map a = ResidualTwirl.twirl B X U a := by
  simp [retained,ResidualTwirl.twirl,displacement,KrausChannel.uniformUnitary,
    KrausChannel.randomUnitary_map,Finset.smul_sum]

















end Nonadditivity.ChartRecord

end

/-! The physical Fourier ensemble for a retained Weyl subspace. -/

open Nonadditivity
open Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)

theorem solution (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    let b := (retained B X ha U).output a
    ∃ C : U → CMatrix M,
      (∑ u,C u ⊗ₖ X.W u.val) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b ∧
      ∃ hv : ∑ u, mass (Flagged.bellAmplitude (C u))=1,
      (full B X ha |>.output a).vonNeumann-b.vonNeumann ≤ shannon (fun u => mass (Flagged.bellAmplitude (C u))) ∧
      (vectorEnsemble (fun u => Flagged.bellAmplitude (C u)) hv).holevoInformation*Real.log 2 ≤
        2*(memory b).vonNeumann := by
  let b := (retained B X ha U).output a
  have hb : b.matrix = ResidualTwirl.twirl B X U a.matrix := retained_map B X ha U _
  obtain ⟨C,hC⟩ := ResidualTwirl.sqrt_twirl B X U ha hn h₂ hd a.positive
  let c : ℂ := Real.sqrt (Fintype.card R)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have heq : (∑ u,C u ⊗ₖ X.W u.val)=c • Affinity.root b := by
    rw [Affinity.root_eq_cfc,hb,hC,←Finset.smul_sum]
    change _=c • c⁻¹ • _
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hD (u v : U) : ((X.W u.val)ᴴ * X.W v.val).trace = if u=v then (Fintype.card R:ℂ) else 0 := by
    simpa [Subtype.val_inj,eq_comm] using WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace u.val v.val
  obtain ⟨hv,hmem⟩ := memory_information_from_expansion C (fun u : U => X.W u.val) b hD heq
  refine ⟨C,heq,hv,?_,hmem⟩
  rw [←full_retained B X ha U hn h₂ hd a]
  apply physical_word_gain C (fun u : U => X.W u.val) b (displacement B X ha)
    (fun y u => ZMod.stdAddChar (B y u.val)) hD heq
  · exact fun y u => ChartFourier.component_character B X ha h₂ y u.val (C u)
  · apply normalized_characters
    intro u v
    simpa only [Subtype.val_inj] using ChartFourier.characters B hn u.val v.val
