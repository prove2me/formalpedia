-- Prove2me | solution 1 for Nonadditivity.FourierRecord.word_gain
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:48.329637+00:00
-- url     : https://prove2.me/submissions/102323d4-7c47-46f2-b7ca-219f88b76afc

import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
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
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Theorems.hex_7d.hex_7c.Thm_Nonadditivity_FourierRecord_dephase
import Theorems.hex_7b.hex_ee.Thm_Nonadditivity_FourierRecord_weighted_ket
import Theorems.hex_68.hex_06.Thm_QIT_Ensemble_vonNeumann_average_le_shannon_add_sum
import Theorems.hex_e6.hex_42.Thm_QIT_State_conditionalEntropy_concave
import Theorems.hex_de.hex_5d.Thm_QIT_State_vonNeumann_nonneg

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/









/-!
# Entropy and purity components of `nonadditivity.tex`

The results in the first sections are unconditional statements about finite
probability distributions and complex positive semidefinite matrices. Entropies
use natural logarithms. Divide by `Real.log 2` to obtain the paper's convention.

The Bell weight computation proves the Shannon entropy of the actual list of
weights. It does not claim to prove the quantum mixture entropy inequality,
the complementary-output entropy identity, or the Weyl extension theorem.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section















/-! ## Actual finite quantum density matrices -/






























































/-! ## Bell-mixture weights (the classical component of Lemma `bell`) -/









/-! ## The actual Bell-vector unitary identity -/







end

end Nonadditivity.Entropy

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
















































end Nonadditivity.Affinity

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

namespace QIT

universe u v w

noncomputable section

namespace Ensemble

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]







omit [DecidableEq ι] in
/-- Taking the `B` marginal commutes with forming the ensemble average. -/
theorem marginalBipartiteB_averageState (E : Ensemble ι (Prod a b)) :
    E.marginalBipartiteB.averageState = E.averageState.marginalB := by
  apply State.ext
  ext b₁ b₂
  simp [marginalBipartiteB, Ensemble.averageState_matrix, State.marginalB,
    QIT.partialTraceA, Matrix.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

end Ensemble

namespace State

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

















end State

namespace Ensemble

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]

















end Ensemble

end

end QIT



/-! The two entropy inequalities used with the Fourier coefficient register.
The purification orbit and the coefficient ensemble share their average
density matrix. The words need not be independent. -/
noncomputable section
namespace Nonadditivity.RecordEntropy
open QIT
variable {I W A B : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem marginal_holevo (E : QIT.Ensemble I (A × B)) :
    E.marginalBipartiteB.holevoInformation ≤ E.holevoInformation := by
  have h := QIT.State.conditionalEntropy_concave E
  simp only [QIT.State.conditionalEntropy_eq, mul_sub,Finset.sum_sub_distrib] at h
  simp only [QIT.Ensemble.holevoInformation_def, QIT.Ensemble.marginalBipartiteB_averageState,
    QIT.Ensemble.marginalBipartiteB_probs, QIT.Ensemble.marginalBipartiteB_states]
  linarith only [h]

/-- Tracing out the purifying copy bounds the observed entropy gain by the
entropy of the word distribution. Zero probabilities cause no exceptions. -/
theorem word_entropy (orbit : QIT.Ensemble I (A × B)) (coeff : QIT.Ensemble W (A × B))
    (same : orbit.averageState = coeff.averageState)
    (pure : ∀ w, (coeff.states w).vonNeumann = 0)
    (gain : ℝ) (h : gain = orbit.marginalBipartiteB.holevoInformation) :
    gain ≤ -(∑ w, QIT.xlog2 (coeff.probs w)) := by
  rw [h]
  apply (marginal_holevo orbit).trans
  have bound := QIT.Ensemble.vonNeumann_average_le_shannon_add_sum coeff
  simp only [pure, mul_zero, Finset.sum_const_zero, add_zero] at bound
  rw [QIT.Ensemble.holevoInformation_def, same]
  exact (sub_le_self _ (Finset.sum_nonneg (fun i _ => mul_nonneg (orbit.probs i).coe_nonneg
    (QIT.State.vonNeumann_nonneg _)))).trans bound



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













theorem ket_pure (v : D → ℂ) : (ket v).vonNeumann = 0 := pureState_entropy_zero _ _





omit [DecidableEq W] in
theorem vector_average (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (vectorEnsemble v hv).averageState.matrix = ∑ w, QIT.rankOneMatrix (v w) := by
  rw [QIT.Ensemble.averageState_matrix]
  apply Finset.sum_congr rfl
  intro w _
  change (⟨mass (v w), mass_nonneg _⟩ : ℝ≥0) • (ket (v w)).matrix = _
  exact weighted_ket _
















open scoped Kronecker







variable {I : Type*} [Fintype I] [Nonempty I]







omit [DecidableEq D] [Nonempty D] in
private theorem trace_rank (v : D → ℂ) : (QIT.rankOneMatrix v).trace.re = mass v := by
  simp only [Matrix.trace, Matrix.diag_apply, QIT.rankOneMatrix_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, mass]



theorem dephased_average (v : W → D → ℂ) (ψ : I → D → ℂ) (χ : I → W → ℂ)
    (hv : ∑ w, mass (v w) = 1) (hunit : ∀ y, mass (ψ y) = 1)
    (hψ : ∀ y i, ψ y i = ∑ w, χ y w * v w i)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    (Nonadditivity.FourierRecord.ensembleUniform (fun y => FlagEntropy.toState (ket (ψ y)))).averageState =
      (vectorEnsemble v hv).averageState := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix, vector_average, ← dephase v ψ χ hψ hc]
  apply Finset.sum_congr rfl
  intro y _
  have ht := weighted_ket (ψ y)
  rw [hunit, Complex.ofReal_one, one_smul] at ht
  change (Nonadditivity.FourierRecord.uniform I) • (ket (ψ y)).matrix = _
  rw [ht]
  ext i j : 1
  simp [Nonadditivity.FourierRecord.uniform, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul]

private theorem vector_entropy (v : D → ℂ) : (FlagEntropy.toState (ket v)).vonNeumann = 0 := by
  have h := FlagEntropy.toState_entropy (ket v)
  rw [ket_pure] at h
  exact (mul_eq_zero.mp h).resolve_right (Real.log_pos one_lt_two).ne'

omit [DecidableEq W] in
private theorem prob_entropy (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (-(∑ w, QIT.xlog2 ((vectorEnsemble v hv).probs w)))*Real.log 2 = shannon (fun w => mass (v w)) :=
  FlagEntropy.shannon_bits_to_nats (fun w => mass (v w))

omit [DecidableEq D] [Nonempty D] in
/-- The second subsystem of the vectorized transpose is the original
physical output, allowing the first subsystem to be traced out. -/
private theorem partial_purification (A : CMatrix D) :
    QIT.partialTraceA (QIT.rankOneMatrix (Flagged.bellAmplitude Aᵀ)) = A*Aᴴ := by
  ext i j : 1
  rfl

















end Nonadditivity.FourierRecord

end

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/

open Nonadditivity
open Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]




































open scoped Kronecker







variable {I : Type*} [Fintype I] [Nonempty I]

theorem solution (F : W → CMatrix D) (a : DensityMatrix D) (U : I → unitary (CMatrix D))
    (χ : I → W → ℂ)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0)
    (hF : ∀ y, (U y : CMatrix D)*Affinity.root a*(U y : CMatrix D)ᴴ = ∑ w, χ y w • F w)
    (hv : ∑ w, mass (Flagged.bellAmplitude (F w)ᵀ)=1) :
    ((KrausChannel.uniformUnitary U).output a).vonNeumann - a.vonNeumann ≤
      shannon (fun w => mass (Flagged.bellAmplitude (F w)ᵀ)) := by
  classical
  let v (w : W) := Flagged.bellAmplitude (F w)ᵀ
  let T (y : I) := (U y : CMatrix D)*Affinity.root a*(U y : CMatrix D)ᴴ
  let ψ (y : I) := Flagged.bellAmplitude (T y)ᵀ
  let s (y : I) := a.unitaryConjugate (U y)
  have hm (y : I) : T y*(T y)ᴴ = (s y).matrix := by
    have hu : (U y : CMatrix D)ᴴ*(U y : CMatrix D) = 1 := Unitary.coe_star_mul_self _
    let X := Affinity.root a
    have hx : Xᴴ = X := (Affinity.root_psd a).isHermitian.eq
    change ((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)*((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)ᴴ =
      (U y : CMatrix D)*a.matrix*(U y : CMatrix D)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hx]
    rw [show ((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)*((U y : CMatrix D)*(X*(U y : CMatrix D)ᴴ)) =
      (U y : CMatrix D)*X*((U y : CMatrix D)ᴴ*(U y : CMatrix D))*X*(U y : CMatrix D)ᴴ by noncomm_ring,
      hu, Matrix.mul_one, Matrix.mul_assoc _ X X, show X*X=a.matrix from Affinity.root_sq a]
  have hmarg (y : I) : QIT.partialTraceA (QIT.rankOneMatrix (ψ y)) = (s y).matrix :=
    (partial_purification (T y)).trans (hm y)
  have hψ (y : I) : mass (ψ y)=1 := by
    rw [← trace_rank, ← QIT.partialTraceA_trace (QIT.rankOneMatrix (ψ y)), hmarg, (s y).normalized, Complex.one_re]
  have he (y : I) (i : D×D) : ψ y i = ∑ w, χ y w*v w i := by
    change T y i.2 i.1 = _
    rw [show T y = _ from hF y, Matrix.sum_apply]
    rfl
  let orbit := Nonadditivity.FourierRecord.ensembleUniform (fun y => FlagEntropy.toState (ket (ψ y)))
  let coeff := vectorEnsemble v hv
  have hs (y : I) : orbit.marginalBipartiteB.states y = FlagEntropy.toState (s y) := by
    apply QIT.State.ext
    change QIT.partialTraceA (ket (ψ y)).matrix = _
    have hh := weighted_ket (ψ y)
    rw [hψ, Complex.ofReal_one, one_smul] at hh
    rw [hh, hmarg]
    rfl
  let b := (KrausChannel.uniformUnitary U).output a
  have havg : orbit.marginalBipartiteB.averageState = FlagEntropy.toState b := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    change _ = (KrausChannel.uniformUnitary U).map a.matrix
    rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    apply Finset.sum_congr rfl
    intro y _
    rw [hs]
    change (Nonadditivity.FourierRecord.uniform I) • (s y).matrix = _
    ext i j : 1
    simp [Nonadditivity.FourierRecord.uniform, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul, s, DensityMatrix.unitaryConjugate, Matrix.star_eq_conjTranspose]
  have hEntropy (y : I) : (orbit.marginalBipartiteB.states y).vonNeumann * Real.log 2 = a.vonNeumann := by
    rw [hs, FlagEntropy.toState_entropy, DensityMatrix.unitaryConjugate_entropy]
  have hgain : orbit.marginalBipartiteB.holevoInformation * Real.log 2 = b.vonNeumann - a.vonNeumann := by
    rw [QIT.Ensemble.holevoInformation_def, sub_mul, havg, FlagEntropy.toState_entropy, Finset.sum_mul]
    simp only [mul_assoc, hEntropy]
    rw [← Finset.sum_mul, ← NNReal.coe_sum, orbit.marginalBipartiteB.weights_sum, NNReal.coe_one, one_mul]
  have hn := RecordEntropy.word_entropy orbit coeff (dephased_average v ψ χ hv hψ he hc)
    (fun w => vector_entropy _) _ rfl
  have ht := mul_le_mul_of_nonneg_right hn (Real.log_pos one_lt_two).le
  rw [hgain] at ht
  exact ht.trans_eq (prob_entropy v hv)
