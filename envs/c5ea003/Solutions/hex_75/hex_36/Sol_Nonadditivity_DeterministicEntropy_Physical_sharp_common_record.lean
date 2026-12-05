-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.sharp_common_record
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:09.098857+00:00
-- url     : https://prove2.me/submissions/3ae52df8-90ff-4892-9fa2-617b0ad034cc

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
import Definitions.hex_0e.hex_89.Def_CapacityGap_TrialBounds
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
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
import Theorems.hex_a1.hex_8f.Thm_Nonadditivity_DeterministicEntropy_Physical_fourier_record
import Theorems.hex_84.hex_d6.Thm_Nonadditivity_DeterministicEntropy_Physical_sum_rows
import Theorems.hex_b1.hex_be.Thm_Nonadditivity_MaskAction_conditional_coefficient
import Theorems.hex_7b.hex_4b.Thm_Nonadditivity_MaskIntersection_completed_mask_test
import Theorems.hex_be.hex_a8.Thm_Nonadditivity_MaskIntersection_eq_of_coefficients

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p




theorem bits_sites (b : Mask) : bits (sites b) = b := by funext i; simp [bits,sites]





variable (P : System p m d) (ρ : DensityMatrix d)











end Nonadditivity.PhysicalSprinkling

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


theorem completion_bits (b : Mask) : bits (completion A b)=coreMask A b := bits_sites _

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

/-! Linearity and normalization of the joint mask and restoration law. -/
noncomputable section
namespace Nonadditivity.IntegratedRecovery
open MaskDerivative RegularMasks





theorem joint_first {s : ℕ} (l t : ℝ) (f : (Fin s → Bool) → ℝ) :
    joint l t (fun b _ => f b)=mean f l := by
  simp only [joint,mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]



end Nonadditivity.IntegratedRecovery

end

/-! A test invariant under a mask twirl is invariant under every larger mask. -/
namespace Nonadditivity.SMFiniteShift
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A physical mask test stays invariant when further coordinates are retained. -/
theorem fixed_on_larger {p M : ℕ} [NeZero p] [Nonempty d]
    (S : PhysicalSprinkling.System p M d) (T U : Fin M → Bool)
    (extendsMask : ∀ i, T i = true → U i = true) (L : Matrix d d ℂ)
    (fixed : (MaskAction.conditionalChannel T S.U).map L = L) :
    (MaskAction.conditionalChannel U S.U).map L = L := by
  apply MaskIntersection.eq_of_coefficients S.W S.card S.orth
  intro v
  rw [MaskAction.conditional_coefficient S.U S.W S.conj]
  split_ifs with kept
  · rfl
  · have absent : ¬ ∀ i, v i ≠ 0 → T i = true :=
      fun ht => kept fun i hi => extendsMask i (ht i hi)
    simpa only [fixed, if_neg absent] using
      (MaskAction.conditional_coefficient S.U S.W S.conj T L v).symm

end Nonadditivity.SMFiniteShift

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

/-! A single Fourier record for the sharpened heterogeneous trial. Its
information, word entropy, packing and error rate refer to the same tests. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical

open LocalChart PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy Affinity Finset
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin (n*m) → Bool

set_option maxHeartbeats 1500000 in

theorem solution (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (ρ : DensityMatrix d) (L : Mask → Fin (n*m) → Mat d) (l t k : ℝ)
    (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1) (hk : 0<k)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) (noise A Y)).map (L b i)=L b i ∧
      (MaskAction.conditionalChannel b (noise A Y)).map (L b i)≤(k/p) • 1) :
    let S := system A h₂ Y hd
    let C := completion A
    let f := deficit S ρ
    let mask := fun b c => joinMask (bits (C b)) c
    let err := fun b c i => residualRejection (state S ρ (mask b c)) (L b i) (k/p)
    ∃ R : Assignment A, R.Packed k ∧
      TrialBounds.gain C f l t ≤ R.wordRate l t ∧ R.infoRate l t ≤ TrialBounds.memory C f (Real.log p) l ∧
      R.errorRate l t = average C l t err / ((n*m:ℕ):ℝ) := by
  intro S C f mask err
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' := div_pos hk hp
  have ext (b : Mask) (j : Fin (n*m)) (on : b j=true) : coreMask A b j = true := by
    rw [←completion_bits A b]
    exact decide_eq_true (contains A b (by simp [sites,on]))
  have coreTests (b : Mask) (i : Fin (n*m)) (off : coreMask A b i=false) := by
    obtain ⟨pos,con,fixed,pack⟩ := tests b i
    have incl (j : Fin (n*m)) : Function.update b i true j = true →
        Function.update (coreMask A b) i true j = true := by
      by_cases eq : j=i
      · subst j; simp
      · simpa only [Function.update_of_ne eq] using ext b j
    have packed := MaskIntersection.completed_mask_test S.U S.W S.card S.orth S.conj b (coreMask A b)
      (ext b) i off (L b i) fixed
    exact And.intro pos (And.intro con (And.intro (SMFiniteShift.fixed_on_larger S _ _ incl _ fixed) (packed.le.trans pack)))
  choose R word info effect pack readout _ using fun (b c : Mask) =>
    fourier_record A Y h₂ hd ρ b c (L b) (k/p) hp' (coreTests b)
  refine ⟨R, fun b c => ⟨effect b c, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [show (p:ℝ)*(k/p)=k by field_simp] using pack b c
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n*m))
    have point (b c : Mask) : f (mask b c)-f (bits (C b)) ≤ shannon (R b c).prob := by
      simp only [mask,show ∀ b : Mask, bits (C b)=coreMask A b from completion_bits A]
      exact word b c
    exact MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n*m))
    let bound (b : Mask) := ((C b).card:ℝ)*Real.log p-2*f (bits (C b))
    have point (b c : Mask) : (R b c).information ≤ bound b := by
      simpa only [bound,show ∀ b : Mask, bits (C b)=coreMask A b from completion_bits A] using info b c
    have integrated := MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (point b))
    change RegularMasks.joint l t (fun b c => (R b c).information) ≤
      RegularMasks.joint l t (fun b _ => bound b) at integrated
    rwa [IntegratedRecovery.joint_first] at integrated
  · have rows (b c : Mask) : (∑ j, ∑ i, (R b c).error j i) =
        ∑ i, if joinMask (bits (C b)) c i then 0 else err b c i := by
      simp_rw [readout b c]
      dsimp only [err, mask]
      rw [completion_bits A b]
      exact sum_rows A b c (fun i => residualRejection (output A Y ρ (joinMask (coreMask A b) c)) (L b i) (k/p))
    change RegularMasks.joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ) = _
    simp_rw [rows]
    rfl
