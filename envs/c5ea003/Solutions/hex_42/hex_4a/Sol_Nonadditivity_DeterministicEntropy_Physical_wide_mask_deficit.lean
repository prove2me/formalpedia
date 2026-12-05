-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.wide_mask_deficit
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:09.030954+00:00
-- url     : https://prove2.me/submissions/6227b55c-365e-4e3c-b94a-7c8409e515a7

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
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
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
import Theorems.hex_93.hex_4d.Thm_Nonadditivity_DeterministicCatalogue_current_translated_error
import Theorems.hex_d1.hex_07.Thm_Nonadditivity_DeterministicCatalogue_current_trial_budget
import Theorems.hex_aa.hex_3a.Thm_Nonadditivity_DeterministicCatalogue_wide_row_losses
import Theorems.hex_48.hex_b8.Thm_Nonadditivity_DeterministicEntropy_Physical_completion_mean
import Theorems.hex_75.hex_36.Thm_Nonadditivity_DeterministicEntropy_Physical_sharp_common_record
import Theorems.hex_03.hex_db.Thm_Nonadditivity_DeterministicEntropy_Physical_sharp_omitted_subset
import Theorems.hex_ff.hex_25.Thm_Nonadditivity_DeterministicEntropy_Physical_shift_on_queries
import Theorems.hex_03.hex_5a.Thm_Nonadditivity_DeterministicEntropy_Physical_wide_irregular_fraction
import Theorems.hex_be.hex_2a.Thm_Nonadditivity_DeterministicEntropy_Physical_wide_record_lower
import Theorems.hex_c0.hex_bc.Thm_Nonadditivity_NonadditiveMeanCore_mass_lower_mean
import Theorems.hex_70.hex_56.Thm_Nonadditivity_QualitativeParameters_wide_channel_parameters
import Theorems.hex_cb.hex_86.Thm_Nonadditivity_SMFiniteBin_omitted_probability
import Theorems.hex_86.hex_6c.Thm_Nonadditivity_SMFiniteCompletion_enlarged_mask
import Theorems.hex_6c.hex_d8.Thm_Nonadditivity_SMFiniteCompletion_retained_entropy
import Theorems.hex_ef.hex_a1.Thm_Nonadditivity_SMFiniteTilt_wide_original_effects
import Theorems.hex_9b.hex_7c.Thm_Nonadditivity_SMPhysicalSecants_wide_mask_secants

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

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

/-! The finite shift estimate on the eligible coordinates of an arbitrary
completion, with the actual original tests, output states, and Born readout. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy PhysicalSprinkling SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder



/-- Specializing the translated-test multiplier to the alphabet size gives the finite trial bound. -/
theorem sharp_shift_on_queries {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+(p:ℝ))*(average C l t raw/count)) - (1+2*(p:ℝ))/(p:ℝ)^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) :=
  shift_on_queries P ρ C inc L err tests l t k hl ht hN (p:ℝ)
    (Nat.cast_pos.mpr (NeZero.pos p)) mq

end Nonadditivity.DeterministicEntropy.Physical

end

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool






theorem core_at (b : Mask) (j : Fin n) (i : Fin m) :
    coreMask A b (finProdFinEquiv (j,i))=localMask A b j i := by
  simp [coreMask,join]




















section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)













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

/-! Masks, query indices, and normalized rates for a Fourier ensemble on a
heterogeneous sequence of blocks. Each block uses its own core completion. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling SprinkledMask RegularMasks
open MaskDerivative Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool




theorem contains (b : Mask) : sites b ⊆ completion A b := by
  intro i hi
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := (A j).contains (sectionMask b j) (a:=i)
  have hit := h (by simpa only [Collision.trueSites,sectionMask,sites,mem_filter,mem_univ,true_and] using hi)
  simpa only [completion,sites,mem_filter,mem_univ,true_and,core_at,localMask,bits,
    decide_eq_true_eq] using hit









namespace Assignment
variable {A} (R : Assignment A)




end Assignment

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)


end Nonadditivity.DeterministicEntropy.Physical

end

/-! Normalized entropy gain and memory for a completed mask and its independent restoration. -/
noncomputable section
namespace Nonadditivity.TrialBounds
open PhysicalSprinkling SprinkledMask MaskDerivative RegularMasks Finset
open scoped Classical
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_const (l a : ℝ) : mean (fun _ : Mask => a) l = a := by
  change (∑ b : Mask,(∏ i,bit l (b i))*a)=a
  rw [←sum_mul,MaskCounts.normalized,one_mul]



theorem mean_zero (f : Mask → ℝ) : mean f 0=f (fun _ => false) := by
  unfold mean
  rw [sum_eq_single (fun _ => false)]
  · simp [bit]
  · intro b _ hb
    obtain ⟨i,h⟩ := Function.ne_iff.mp hb
    have h' : b i=true := Bool.eq_true_of_not_eq_false h
    rw [prod_eq_zero (mem_univ i) (by simp [h',bit]),zero_mul]
  · simp

theorem gain_eq (f : Mask → ℝ) (C : Mask → Finset (Fin N)) (l t : ℝ) :
    joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b))) =
      sprinkled f (fun b => bits (C b)) l t-sprinkled f (fun b => bits (C b)) l 0 := by
  have off (b : Mask) : mean (fun c => f (joinMask (bits (C b)) c)) 0=f (bits (C b)) := by
    rw [mean_zero]
    congr 1
    funext i
    simp [joinMask]
  have sub (v : ℝ) (a b : Mask → ℝ) : mean (fun i => a i-b i) v=mean a v-mean b v := by
    simp only [mean,mul_sub,Finset.sum_sub_distrib]
  unfold joint sprinkled
  simp_rw [off]
  simp_rw [sub,mean_const]




end Nonadditivity.TrialBounds

end

/-! The finite heterogeneous entropy shortfall at the revised catalogue width. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting RegularMasks
open Entropy Affinity Finset DeterministicCatalogue
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin (n*m) → Bool

set_option maxHeartbeats 3000000 in

theorem solution (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (Q : QualitativeParameters.Bounds p) (big : 336≤Q.L) (hm : 0<m) (hn : 0<n)
    (large : 2*sharpHalfWidth p ≤ m) (ρ : DensityMatrix d) (η : ℝ) (hη : 0≤η)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J (NonadditiveList.weightedWordCutoff p))
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    mean (deficit (system A h₂ Y hd) ρ) Q.l ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + η - Real.log 2*sharpShortfall p) := by
  by_contra! near
  let N := n*m
  let S := system A h₂ Y hd
  let C := completion A
  let f := deficit S ρ
  let l2 := Real.log 2
  let ε := η/l2
  let t := 15/Q.L
  let r := 1/Real.sqrt m
  let θ := (1-Q.l)*t
  let x := ((10^6*Q.L)^4)⁻¹
  let s := sharpShortfall p
  let W := Q.theta/l2
  let ellB := Q.L/l2
  let h (v : ℝ) := mean f v/((N:ℝ)*l2)
  let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
  have lpos : 0<l2 := Real.log_pos one_lt_two
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith only [big]
  have HN : 0<N := Nat.mul_pos hn hm
  have Npos : 0<(N:ℝ) := Nat.cast_pos.mpr HN
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hl : 0<Q.l := by linarith only [Q.retention_lo]
  have hl' : Q.l<1 := by linarith only [Q.retention_hi]
  have ht : 0<t := div_pos (by norm_num) lp
  obtain ⟨half,high,_,_⟩ := QualitativeParameters.wide_channel_parameters Q big
  have ht' : t ≤ 0.045 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have hθ : 0<θ := mul_pos (sub_pos.mpr hl') ht
  have hθ' : Q.l+2*θ≤0.55 := by
    have θt : θ≤0.5*t := mul_le_mul_of_nonneg_right (by linarith only [half]) ht.le
    linarith only [high,ht',θt]
  have hL : Q.l∈Set.Icc 0 1 := ⟨hl.le,hl'.le⟩
  have hT : t∈Set.Icc 0 1 := ⟨ht.le,by linarith only [ht']⟩
  have Wbits : Real.logb 2 ((p:ℝ)/Q.root)=W := by rw [Real.logb,←Q.theta_eq]
  have ellBits : Real.logb 2 (p:ℝ)=ellB := by rw [Real.logb,←Q.L_eq]
  have radial : ∑ v, Q.u^(univ.filter (fun i => v i≠0)).card*Complex.normSq (ρ.matrix*S.W v).trace ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε)) := by
    apply rad.trans_eq
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp only [ε,l2,Real.logb,N]
    field_simp
    ring
  have slack : δ ≤ s := by
    change (N:ℝ)*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2+η-l2*s) < mean f Q.l at near
    change Q.l*(Q.theta/l2)-(Real.log (1+Q.k*Q.u^2)/l2)/2+η/l2-mean f Q.l/((N:ℝ)*l2) ≤ s
    apply (mul_le_mul_iff_of_pos_right (mul_pos Npos lpos)).mp
    field_simp [Npos.ne',lpos.ne']
    linarith only [near]
  have bigp : 336 ≤ Real.log (p:ℝ) := Q.L_eq ▸ big
  have localTests := SMFiniteTilt.wide_original_effects S ρ Q HN bigp radial
  dsimp only at localTests
  rw [Wbits,←Q.L_eq] at localTests
  obtain ⟨E, physical, accepted⟩ := localTests slack
  let L (b : Mask) (i : Fin N) := E (b,i)
  have denominator : 0 < (10^6:ℝ)*Q.L := by positivity
  have ω : 0 < 4/(10^6*Q.L) := div_pos (by norm_num) denominator
  have clip : (2:ℝ)^(-(4/(10^6*Q.L))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr ω.le)
  have tests (b : Mask) (i : Fin N) : 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) S.U).map (L b i)=L b i ∧
      (MaskAction.conditionalChannel b S.U).map (L b i) ≤ (Q.root/p) • 1 := by
    obtain ⟨pos,con,pack,fixed⟩ := physical (b,i)
    have unit : (2:ℝ)^(-(4/(10^6*Q.L))) • (1:Mat d) ≤ 1 := by
      simpa only [one_smul] using (smul_le_smul_of_nonneg_right clip
        (Matrix.PosSemidef.one.nonneg (n:=d) (𝕜:=ℂ)))
    exact ⟨pos,con.trans unit,fixed,by simpa only [inv_div] using pack⟩
  obtain ⟨R,packed,word,info,errEq⟩ := sharp_common_record A h₂ Y hd ρ L Q.l t Q.root hL hT Q.root_pos tests
  obtain ⟨fracBound,wordBound,divPos,divBound,infoBound,errBudget⟩ := current_trial_budget Q big large
  let count := average C Q.l t (fun _ _ _ => 1)
  have cost : mean (NonadditiveMeanCore.added C) Q.l ≤ (N:ℝ)*r := by
    rw [show C=completion A from rfl,completion_mean]
    have med : ∑ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ (n:ℝ)*Real.sqrt m := by
      simpa using sum_le_sum (s:=univ) (fun j _ => size j)
    refine med.trans_eq ?_
    dsimp only [N,r]
    rw [Nat.cast_mul]
    field_simp [(Real.sqrt_pos.mpr mp).ne']
    exact Real.sq_sqrt mp.le
  have frac : 0.47 ≤ count/(N:ℝ) := by
    have mass := NonadditiveMeanCore.mass_lower_mean C ((N:ℝ)*r) Q.l t (contains A) cost hT.2
    apply (le_div_iff₀ Npos).mpr
    calc
      _ ≤ ((1-t)*(1-Q.l-r))*(N:ℝ) := mul_le_mul_of_nonneg_right fracBound.le Npos.le
      _ = _ := by ring
      _ ≤ _ := mass
  have countP : 0<count := by
    have := (le_div_iff₀ Npos).mp frac
    linarith only [this,Npos]
  let mask (b c : Mask) := joinMask (bits (C b)) c
  let D (b c : Mask) (i : Fin N) := relativeEntropy (state S ρ (Function.update (mask b c) i true)) (state S ρ (mask b c))
  let meanD := average C Q.l t D/count/l2
  let err (b c : Mask) (i : Fin N) := residualRejection (state S ρ (mask b c)) (L b i) (Q.root/p)
  let old (b : Mask) (i : Fin N) := 1-((state S ρ (Function.update b i true)).matrix*L b i).trace.re
  let oldMean := average C Q.l t (fun b _ i => old b i)/count
  have sec := SMPhysicalSecants.wide_mask_secants S ρ Q HN big hθ hθ' radial
  dsimp only at sec
  rw [Wbits] at sec
  have gains : W-2*x ≤ deriv h Q.l ∧ h (Q.l+2*θ)-h (Q.l+θ)≤θ*W+11.68*θ^2+s+2*θ*x := sec slack
  have enlarged := SMFiniteCompletion.enlarged_mask S ρ C (contains A) HN hl hl' ht
    (by linarith only [ht']) cost countP
  have wordLower : 5.40 ≤ R.wordRate Q.l t/l2 := by
    have w := enlarged.1
    have base : 5.40 ≤ (sprinkled f (fun b => bits (C b)) Q.l t-sprinkled f (fun b => bits (C b)) Q.l 0)/((N:ℝ)*l2) := by
      apply le_trans _ w
      rw [ellBits]
      exact wordBound.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
        gains.1 hθ.le) _)
    have lower := div_le_div_of_nonneg_right word lpos.le
    change 5.40 ≤ R.wordRate Q.l t/l2
    apply base.trans
    apply le_trans _ lower
    simp only [TrialBounds.gain,TrialBounds.gain_eq,div_div]
    exact le_rfl
  have divUpper : meanD ≤ W+6*t := by
    have e := enlarged.2
    change (θ-t*r)*meanD ≤ h (Q.l+2*θ)-h (Q.l+θ)+r*Real.logb 2 p at e
    rw [ellBits] at e
    have room := (div_le_iff₀ divPos).mp divBound
    change 11.68*θ^2+s+2*θ*x+(ellB+t*W)*r ≤ 6*t*(θ-t*r) at room
    apply (mul_le_mul_iff_of_pos_left divPos).mp
    nlinarith only [gains.2,e,room]
  have infoUpper : R.infoRate Q.l t/l2 ≤ 1.03 := by
    have cap := SMFiniteCompletion.retained_entropy S ρ C (contains A) (k:=Q.root) (u:=Q.u)
      HN hL Q.root_pos (div_nonneg hη lpos.le) cost
    dsimp only at cap
    rw [←Q.k_eq,Wbits,ellBits] at cap
    change TrialBounds.memory C f (Real.log p) Q.l/l2 ≤
      Q.l*Real.logb 2 (Q.root^2/p)+Real.logb 2 (1+Q.k*Q.u^2)+r*ellB+2*δ at cap
    have sqr : Q.root^2≤(p:ℝ) := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
    have sign := Real.logb_nonpos (by norm_num : 1<(2:ℝ))
      (div_nonneg (sq_nonneg Q.root) pp.le) ((div_le_one pp).mpr sqr)
    have moment := Real.logb_le_logb_of_le (by norm_num : 1<(2:ℝ))
      (show 0<1+Q.k*Q.u^2 by nlinarith only [mul_nonneg Q.kpos.le (sq_nonneg Q.u)])
      (show 1+Q.k*Q.u^2≤2.03 by linarith only [Q.moment_weight])
    apply (div_le_div_of_nonneg_right info lpos.le).trans
    exact cap.trans (le_trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le sign,moment,slack]) infoBound)
  have oldUpper : oldMean ≤ 13/(10^6*Q.L) := by
    have pos (b : Mask) (i : Fin N) : 0 ≤ old b i := by
      let a := state S ρ (Function.update b i true)
      have bound := trace_mono a.matrix a.positive (tests b i).2.1
      simpa only [old,Matrix.mul_one,a.normalized,Complex.one_re,sub_nonneg] using bound
    have subset := sharp_omitted_subset C (contains A) hL hT HN hl' old pos
    have qa := subset.trans (mul_le_mul_of_nonneg_left accepted (sub_nonneg.mpr hL.2))
    change average C Q.l t (fun b _ i => old b i)/(N:ℝ) ≤ (1-Q.l)*(3*(4/(10^6*Q.L))) at qa
    apply (div_le_iff₀ countP).mpr
    have qr := (div_le_iff₀ Npos).mp qa
    have mass := (le_div_iff₀ Npos).mp frac
    have scaled := mul_le_mul_of_nonneg_left mass (div_nonneg (by norm_num : (0:ℝ)≤13) denominator.le)
    apply qr.trans (le_trans _ scaled)
    rw [←mul_assoc (13/(10^6*Q.L)) 0.47 (N:ℝ)]
    apply mul_le_mul_of_nonneg_right _ Npos.le
    field_simp [denominator.ne']
    linarith only [half]
  have shifted := sharp_shift_on_queries S ρ C (contains A) L err
    (fun b i => ⟨(tests b i).1,(tests b i).2.1,(tests b i).2.2.1⟩)
    Q.l t Q.root hL hT HN countP (fun b c i _ => by
      dsimp only [err,residualRejection,mask]
      rw [sub_sub_cancel]
      field_simp [Q.root_pos.ne'])
  have normalizedError := current_translated_error Q big divUpper oldUpper shifted
  have errUpper : R.errorRate Q.l t ≤ (1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2 := by
    have subset := sharp_omitted_subset C (contains A) hL hT HN hl' (fun _ _ => 1) (fun _ _ => zero_le_one)
    simp only [mul_one] at subset
    change count/(N:ℝ) ≤ (1-Q.l)*(∑ j : Mask × Fin N, SMFiniteBin.omittedWeight Q.l j) at subset
    rw [(SMFiniteBin.omitted_probability HN hL.1 hl').2,mul_one] at subset
    have atMost : count/(N:ℝ) ≤ 1/2 := by linarith only [subset,half]
    have one := Real.rpow_le_one_of_one_le_of_nonpos (x:=(2:ℝ)) one_le_two (show -6*t≤0 by linarith only [ht])
    have e0 : 0≤1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p := by
      linarith only [one,show 0≤(5:ℝ)/Real.sqrt p by positivity]
    change R.errorRate Q.l t = average C Q.l t err/(N:ℝ) at errEq
    rw [errEq,show average C Q.l t err/(N:ℝ) = (average C Q.l t err/count)*(count/N) by field_simp [countP.ne']]
    exact (mul_le_mul_of_nonneg_right normalizedError (div_nonneg countP.le Npos.le)).trans
      ((mul_le_mul_of_nonneg_left atMost e0).trans_eq (by ring))
  have wordCut : 0 < NonadditiveList.weightedWordCutoff p := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨countCost,irregularCost⟩ := wide_row_losses Q big large
  let fraction := joint Q.l t (fun b c => ((currentRegularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ)
  have fractionBound := wide_irregular_fraction A hm hn Q big size
  have irregular : fraction*(0.424*Q.L)/l2 ≤ 0.000424 := by
    have loss := (mul_le_mul_of_nonneg_right fractionBound
      (show 0≤Real.logb 2 (p:ℝ) by rw [ellBits]; exact div_nonneg lp.le lpos.le)).trans irregularCost
    rw [ellBits] at loss
    change fraction*(Q.L/l2) ≤ 0.001 at loss
    linarith only [loss,show fraction*(0.424*Q.L)/l2=0.424*(fraction*(Q.L/l2)) by ring]
  have countLoss : currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m/l2 ≤ 0.000424 := by
    have logp : Real.log p ≤ Real.logb 2 p := by
      rw [Real.logb,le_div_iff₀ lpos]
      exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (by linarith only [Real.log_two_lt_d9])
    have cost := Real.logb_le_logb_of_le one_lt_two (show 0<1+(m:ℝ)*Real.log p by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left logp mp.le) 1)
    have bound := (div_le_div_of_nonneg_right (add_le_add_left
      (add_le_add_left cost (Real.logb 2 (NonadditiveList.weightedWordCutoff p))) (Real.logb 2 p)) mp.le).trans countCost
    calc
      _ = 0.424*((Real.logb 2 (1+(m:ℝ)*Real.log p) +
          Real.logb 2 (NonadditiveList.weightedWordCutoff p)+Real.logb 2 p)/m) := by
        dsimp only [currentPerBlock,l2,Real.logb]
        ring
      _ ≤ 0.424 * 0.001 := mul_le_mul_of_nonneg_left bound (by norm_num)
      _ = _ := by norm_num
  have row := wide_record_lower A hm hn Q big wordCut lists R packed
  rw [←Q.L_eq] at row
  change 0.424*R.wordRate Q.l t - (currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m + fraction*(0.424*Q.L)) -
    1.07*t*Q.theta*R.errorRate Q.l t ≤ R.infoRate Q.l t at row
  have bitRow :=
    div_le_div_of_nonneg_right row lpos.le
  have qr : 1.07*t*W*R.errorRate Q.l t ≤ 0.985 :=
    (mul_le_mul_of_nonneg_left errUpper (show 0≤1.07*t*W by dsimp only [W]; exact mul_nonneg (mul_nonneg (by norm_num) ht.le) (div_nonneg (by linarith only [Q.rate,lp]) lpos.le))).trans errBudget
  have bitEq : (0.424*R.wordRate Q.l t - (currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m + fraction*(0.424*Q.L)) -
      1.07*t*Q.theta*R.errorRate Q.l t)/l2 =
      0.424*(R.wordRate Q.l t/l2)-currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m/l2-fraction*(0.424*Q.L)/l2-
      1.07*t*W*R.errorRate Q.l t := by dsimp only [W]; ring
  rw [bitEq] at bitRow
  have lower : 1.30 < R.infoRate Q.l t/l2 := by
    linarith only [bitRow,wordLower,irregular,countLoss,qr]
  linarith only [lower,infoUpper]
