-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.holevo_le_marginal_add_two_log_card
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:07.245403+00:00
-- url     : https://prove2.me/submissions/5934847f-d6e9-499d-8b54-55d52719db53

import Definitions.hex_1a.hex_1b.Def_CapacityGap_DeterministicExceptional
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
import Mathlib.Data.Matrix.Basis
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
import Theorems.hex_ed.hex_c8.Thm_QIT_State_conditionalEntropy_neg_marginalA_le
import Theorems.hex_86.hex_3e.Thm_QIT_State_prodMarginalsSupportTraceLogTerm_eq_neg_marginal_vonNeumann_sum
import Theorems.hex_1c.hex_69.Thm_QIT_State_relativeEntropyPSDReferenceTraceLogE_prod_marginals_eq_mutualInformation_of_trace_term
import Theorems.hex_10.hex_a8.Thm_QIT_State_vonNeumann_le_log_card
import Theorems.hex_de.hex_5d.Thm_QIT_State_vonNeumann_nonneg
import Theorems.hex_e9.hex_99.Thm_QIT_mutualInformation_dataProcessing_local_channels_ge_of_traceLog_bridge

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

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Alicki--Fannes--Winter continuity

This module contains the scalar entropy terms and finite-dimensional
conditional-entropy continuity theorem used by the
Alicki--Fannes--Winter bound.  The public theorem is source-shaped around the
normalized trace distance `1/2 ‖ρ - σ‖₁` and the modulus
`2 ε log₂ |A| + (1 + ε) h₂(ε / (1 + ε))`.
-/

section

namespace QIT

open Filter
open scoped ComplexOrder MatrixOrder NNReal

universe u v

noncomputable section



namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]













theorem mutualInformation_nonneg (ρ : State (Prod a b)) :
    0 ≤ QIT.mutualInformation ρ := by
  have hDPI :=
    QIT.mutualInformation_dataProcessing_local_channels_ge ρ
      (terminalMeasureChannel a) (terminalMeasureChannel b)
  have hzero :
      QIT.mutualInformation
          (((terminalMeasureChannel a).prod (terminalMeasureChannel b)).applyState ρ) = 0 :=
    mutualInformation_punit_punit_eq_zero _
  linarith





/-- Conditional entropy is bounded above by the logarithm of the left
system dimension. -/
theorem conditionalEntropy_le_log_card_left (τ : State (Prod a b)) :
    τ.conditionalEntropy ≤ log2 (Fintype.card a) := by
  have hI : 0 ≤ QIT.mutualInformation τ := mutualInformation_nonneg τ
  have hA : τ.marginalA.vonNeumann ≤ log2 (Fintype.card a) :=
    vonNeumann_le_log_card τ.marginalA
  rw [QIT.mutualInformation] at hI
  rw [conditionalEntropy_eq]
  linarith

/-- Conditional entropy is bounded below by minus the logarithm of the left
system dimension.  This is the lower half of the finite-dimensional
dimension sandwich used at the end of Winter's AFW proof. -/
theorem conditionalEntropy_neg_log_card_left_le (τ : State (Prod a b)) :
    -log2 (Fintype.card a) ≤ τ.conditionalEntropy := by
  have hAraki : -τ.marginalA.vonNeumann ≤ τ.conditionalEntropy :=
    conditionalEntropy_neg_marginalA_le τ
  have hA : τ.marginalA.vonNeumann ≤ log2 (Fintype.card a) :=
    vonNeumann_le_log_card τ.marginalA
  linarith















end State









































namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]









end State

end

end QIT

end

/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/


open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open scoped BigOperators

theorem solution {ι E G : Type*}
    [Fintype ι] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    (ensemble : QIT.Ensemble ι (E × G)) :
    ensemble.holevoInformation ≤ ensemble.marginalBipartiteB.holevoInformation +
      2 * QIT.log2 (Fintype.card E) := by
  classical
  let L := QIT.log2 (Fintype.card E)
  have h₁ := ensemble.averageState.conditionalEntropy_le_log_card_left
  rw [QIT.State.conditionalEntropy_eq] at h₁
  have h₂ (i : ι) : -L ≤ (ensemble.states i).vonNeumann -
      (ensemble.states i).marginalB.vonNeumann :=
    (ensemble.states i).conditionalEntropy_neg_log_card_left_le
  have weights : (∑ i, (ensemble.probs i).toReal) = 1 := by
    exact_mod_cast ensemble.weights_sum
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (h₂ i) (ensemble.probs i).coe_nonneg)
  simp only [← Finset.sum_mul, weights, one_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [QIT.Ensemble.holevoInformation, QIT.Ensemble.marginalBipartiteB_averageState,
    QIT.Ensemble.marginalBipartiteB_probs, QIT.Ensemble.marginalBipartiteB_states]
  dsimp [L] at hsum
  linarith
