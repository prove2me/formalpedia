-- Prove2me | solution 1 for Nonadditivity.EntropyTwirl.commutingTwirlEntropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:10.008028+00:00
-- url     : https://prove2.me/submissions/10d1bd70-6e81-4905-ab3b-77d5056dec74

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
import Theorems.hex_c0.hex_8c.Thm_Nonadditivity_EntropyTwirl_mixture_holevo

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

/-! Strong subadditivity applied to two independent commuting random-unitary erasures. -/
noncomputable section
namespace Nonadditivity.EntropyTwirl
open Entropy Channels QIT
open FlagEntropy (toState toState_entropy)
open scoped Matrix ComplexOrder NNReal
variable {d I J : Type*} [Fintype d] [DecidableEq d]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]








variable [Nonempty I] [Nonempty J]



private theorem average_orbit {K : Type*} [Fintype K] [Nonempty K]
    (U : K → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    (Nonadditivity.EntropyTwirl.family _ (Nonadditivity.EntropyTwirl.sum_weights K) (fun k => toState (ρ.unitaryConjugate (U k)))).averageState =
      toState (twirl U ρ) := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix]
  change _ = (KrausChannel.uniformUnitary U).map ρ.matrix
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
  apply Finset.sum_congr rfl
  intro k _
  ext a b : 1
  simp [Nonadditivity.EntropyTwirl.family, toState, Nonadditivity.EntropyTwirl.uniformWeight, DensityMatrix.unitaryConjugate,
    NNReal.smul_def, Complex.real_smul, smul_eq_mul, Matrix.star_eq_conjTranspose]

private theorem average_const {K : Type*} [Fintype K] [Nonempty K] (x : ℝ) :
    (∑ j, (Nonadditivity.EntropyTwirl.uniformWeight K j : ℝ) * x) = x := by
  rw [← Finset.sum_mul]
  have h : ∑ j, (Nonadditivity.EntropyTwirl.uniformWeight K j : ℝ) = 1 := by exact_mod_cast Nonadditivity.EntropyTwirl.sum_weights K
  rw [h, one_mul]

private theorem conjugate_twirl {K : Type*} [Fintype K] [Nonempty K]
    (U : K → unitary (Matrix d d ℂ)) (V : unitary (Matrix d d ℂ))
    (h : ∀ (k : K) (ρ : DensityMatrix d),
      (ρ.unitaryConjugate (U k)).unitaryConjugate V = (ρ.unitaryConjugate V).unitaryConjugate (U k))
    (ρ : DensityMatrix d) : twirl U (ρ.unitaryConjugate V) = (twirl U ρ).unitaryConjugate V := by
  apply Entropy.DensityMatrix.ext
  change (KrausChannel.uniformUnitary U).map _ = _ * ((KrausChannel.uniformUnitary U).map _) * _
  simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun A : Matrix d d ℂ => ((1/(Fintype.card K:ℝ):ℝ):ℂ) • A)
    (congrArg DensityMatrix.matrix (h k ρ).symm)

private theorem unitary_entropy (a : DensityMatrix d) (D : unitary (Matrix d d ℂ)) :
      (toState (a.unitaryConjugate D)).vonNeumann = (toState a).vonNeumann :=
    mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
      (by rw [toState_entropy, toState_entropy, DensityMatrix.unitaryConjugate_entropy])

private theorem orbit {K : Type*} [Fintype K] [Nonempty K] (A : K → unitary (Matrix d d ℂ))
      (a : DensityMatrix d) :
      (Nonadditivity.EntropyTwirl.family _ (Nonadditivity.EntropyTwirl.sum_weights K) (fun k => toState (a.unitaryConjugate (A k)))).holevoInformation =
        (toState (twirl A a)).vonNeumann - (toState a).vonNeumann := by
    rw [QIT.Ensemble.holevoInformation_def, average_orbit]
    change _ - (∑ k, (Nonadditivity.EntropyTwirl.uniformWeight K k : ℝ) * (toState (a.unitaryConjugate (A k))).vonNeumann) = _
    simp only [unitary_entropy, average_const]



end Nonadditivity.EntropyTwirl

end

/-! Strong subadditivity applied to two independent commuting random-unitary erasures. -/

open Nonadditivity
open Nonadditivity.EntropyTwirl
open Entropy Channels QIT
open FlagEntropy (toState toState_entropy)
open scoped Matrix ComplexOrder NNReal
variable {d I J : Type*} [Fintype d] [DecidableEq d]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]








variable [Nonempty I] [Nonempty J]

theorem solution (U : I → unitary (Matrix d d ℂ)) (V : J → unitary (Matrix d d ℂ))
    (hc : ∀ i j (ρ : DensityMatrix d), (ρ.unitaryConjugate (U i)).unitaryConjugate (V j) =
       (ρ.unitaryConjugate (V j)).unitaryConjugate (U i))
    (ρ : DensityMatrix d) :
    ρ.vonNeumann + (twirl U (twirl V ρ)).vonNeumann ≤
      (twirl U ρ).vonNeumann + (twirl V ρ).vonNeumann := by
  have h := mixture_holevo (Nonadditivity.EntropyTwirl.uniformWeight I) (Nonadditivity.EntropyTwirl.sum_weights I) (Nonadditivity.EntropyTwirl.uniformWeight J) (Nonadditivity.EntropyTwirl.sum_weights J)
    (fun j i => toState ((ρ.unitaryConjugate (V j)).unitaryConjugate (U i)))
  have swap (i : I) : (fun j => toState ((ρ.unitaryConjugate (V j)).unitaryConjugate (U i))) =
      fun j => toState ((ρ.unitaryConjugate (U i)).unitaryConjugate (V j)) := funext fun j =>
        congrArg toState (hc i j ρ).symm
  have hx (i : I) : twirl V (ρ.unitaryConjugate (U i)) = (twirl V ρ).unitaryConjugate (U i) :=
    conjugate_twirl V _ (fun j a => (hc i j a).symm) _
  have sig (i : I) :
      (Nonadditivity.EntropyTwirl.family _ (Nonadditivity.EntropyTwirl.sum_weights J) (fun j => toState ((ρ.unitaryConjugate (V j)).unitaryConjugate (U i)))).averageState =
      toState ((twirl V ρ).unitaryConjugate (U i)) := by
    rw [swap, average_orbit, hx]
  have he := congrArg (fun v : I → QIT.State d => (Nonadditivity.EntropyTwirl.family _ (Nonadditivity.EntropyTwirl.sum_weights I) v).holevoInformation) (funext sig)
  have result := le_trans (he.trans (orbit U (twirl V ρ))).symm.le h
  have rhs (j : J) := orbit U (ρ.unitaryConjugate (V j))
  have comm (j : J) : twirl U (ρ.unitaryConjugate (V j)) = (twirl U ρ).unitaryConjugate (V j) :=
    conjugate_twirl U _ (fun i a => hc i j a) _
  have bound : (toState (twirl U (twirl V ρ))).vonNeumann - (toState (twirl V ρ)).vonNeumann ≤
      (toState (twirl U ρ)).vonNeumann - (toState ρ).vonNeumann := by
    refine result.trans_eq ?_
    rw [← average_const (K := J) ((toState (twirl U ρ)).vonNeumann - (toState ρ).vonNeumann)]
    apply Finset.sum_congr rfl
    intro j _
    have v := rhs j
    rw [comm, unitary_entropy, unitary_entropy] at v
    exact congrArg ((Nonadditivity.EntropyTwirl.uniformWeight J j : ℝ) * ·) v
  have hn := mul_le_mul_of_nonneg_right bound (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  simp only [sub_mul, toState_entropy] at hn
  linarith only [hn]
