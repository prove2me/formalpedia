-- Prove2me | solution 1 for Nonadditivity.SMFiniteCompletion.enlarged_mask
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:51.115072+00:00
-- url     : https://prove2.me/submissions/84ad196a-915e-451b-b3f6-afbc2d93e98c

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Theorems.hex_25.hex_02.Thm_Nonadditivity_EnlargedContact_eligible
import Theorems.hex_1f.hex_98.Thm_Nonadditivity_MaskConvexity_deficit_supermodular
import Theorems.hex_20.hex_39.Thm_Nonadditivity_MaskDerivative_mean_convex
import Theorems.hex_fe.hex_76.Thm_Nonadditivity_MaskIncrement_adjacent_entropy
import Theorems.hex_83.hex_2a.Thm_Nonadditivity_MaskLipschitz_adjacent
import Theorems.hex_fb.hex_6d.Thm_Nonadditivity_NonadditiveMeanCore_coupling_mean
import Theorems.hex_c0.hex_bc.Thm_Nonadditivity_NonadditiveMeanCore_mass_lower_mean
import Theorems.hex_0d.hex_bd.Thm_Nonadditivity_QueryLaw_sum
import Theorems.hex_21.hex_6d.Thm_Nonadditivity_SprinkledMask_convex

namespace Complex
end Complex

namespace Matrix
end Matrix

namespace Nonadditivity.Collision
end Nonadditivity.Collision

namespace Nonadditivity.EntropyTwirl
end Nonadditivity.EntropyTwirl

namespace Nonadditivity.FlagEntropy
end Nonadditivity.FlagEntropy

namespace QIT.Channel
end QIT.Channel

namespace QIT.Classical
end QIT.Classical

namespace QIT.Ensemble
end QIT.Ensemble

namespace QIT.HermitianMatrix
end QIT.HermitianMatrix

namespace QIT.HypothesisTesting.Audenaert
end QIT.HypothesisTesting.Audenaert

namespace QIT.LinearIsometry
end QIT.LinearIsometry

namespace QIT.LinearMap
end QIT.LinearMap

namespace QIT.Matrix
end QIT.Matrix

namespace QIT.MatrixMap
end QIT.MatrixMap

namespace QIT.POVM
end QIT.POVM

namespace QIT.PureVector
end QIT.PureVector

namespace QIT.ReferenceIsometry
end QIT.ReferenceIsometry

namespace QIT.ReferenceUnitary
end QIT.ReferenceUnitary

namespace QIT.SchattenOrder
end QIT.SchattenOrder

namespace QIT.State
end QIT.State

namespace QIT.SubnormalizedState
end QIT.SubnormalizedState

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]









private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, Nonadditivity.MaskDerivative.omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : Nonadditivity.MaskDerivative.omitWeight p i (form x a) = Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change Nonadditivity.MaskDerivative.omitWeight p i (form true a) * _ * _ + Nonadditivity.MaskDerivative.omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)







end
end Nonadditivity.MaskDerivative

/-! Explicit enlarged-mask secants at finite blocklength. -/
noncomputable section
namespace Nonadditivity.EnlargedContact
open MaskDerivative SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem derivative (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    HasDerivAt (sprinkled f core l)
      (mean (fun b => deriv (mean (fun c => f (joinMask (core b) c))) s) l) s := by
  apply HasDerivAt.fun_sum
  intro b _
  exact (mean_hasDerivAt _ s).differentiableAt.hasDerivAt.const_mul _





end Nonadditivity.EnlargedContact

end

/-! The Bernoulli entropy deficit of the physical masked Kraus channel. -/
noncomputable section
namespace Nonadditivity.MaskConvexity
open Channels Entropy MaskDerivative
open scoped Matrix
variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p



theorem deficit_convex (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    ConvexOn ℝ (Set.Icc 0 1) (mean (fun b => Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) := by
  exact mean_convex _ (deficit_supermodular U W hcard horth hconj hmul ρ)

end Nonadditivity.MaskConvexity

end

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p










variable (P : System p m d) (ρ : DensityMatrix d)







theorem eligible_identity (b : Mask) (i : Fin m) (hi : b i=false) :
    Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b) =
      deficit P ρ (Function.update b i true)-deficit P ρ b := by
  have h := MaskIncrement.adjacent_entropy P.U P.W P.card P.orth P.conj P.mul b i ρ
  change Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ (Function.update b i false)) =
    (state P ρ (Function.update b i false)).vonNeumann-(state P ρ (Function.update b i true)).vonNeumann at h
  rw [← hi,Function.update_eq_self] at h
  unfold deficit
  linarith only [h]



end Nonadditivity.PhysicalSprinkling

end

/-! Unnormalized eligible-query accounting for the later sprinkling step. -/
noncomputable section
namespace Nonadditivity.QueryAccounting
open Finset MaskDerivative PhysicalSprinkling SprinkledMask MaskCounts
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool







theorem relative_entropy (P : System p m d) (ρ : Entropy.DensityMatrix d) (C : Mask → Finset (Fin m)) (l t : ℝ) :
    let b' := fun b c => joinMask (bits (C b)) c
    average C l t (fun b c i => Affinity.relativeEntropy (state P ρ (Function.update (b' b c) i true))
      (state P ρ (b' b c))) = (1-t)*deriv (sprinkled (deficit P ρ) (fun b => bits (C b)) l) t := by
  dsimp only
  rw [← EnlargedContact.eligible]
  unfold average
  congr 1
  funext b
  congr 1
  funext c
  apply Finset.sum_congr rfl
  intro i _
  cases h : joinMask (bits (C b)) c i <;> simp [h,eligible_identity]





end Nonadditivity.QueryAccounting

end

/-! Joint Bernoulli law of the two masks and a uniformly sampled eligible row. -/
noncomputable section
namespace Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool







theorem weight_pos (C : Mask → Finset (Fin m)) {l t : ℝ} (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (a : Row C) : 0≤weight C l t a := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _
  · cases a.1 j <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]
  · cases a.2.1 j <;> simp [bit,ht.1,sub_nonneg.mpr ht.2]



end Nonadditivity.QueryLaw

end

/-! Finite entropy increments for a completed mask (SM Lemma S10). -/

open Nonadditivity
open Entropy PhysicalSprinkling NonadditiveMeanCore QueryAccounting SprinkledMask MaskDerivative
open scoped Classical Matrix

theorem solution {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t c : ℝ} (hN : 0 < N) (hl : 0 < l) (hl' : l < 1)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (cost : mean (added C) l ≤ N*c)
    (hasQuery : 0 < average C l t (fun _ _ _ => 1)) :
    let h := fun s => mean (deficit P ρ) s / (N * Real.log 2)
    let A := sprinkled (deficit P ρ) (fun b => bits (C b)) l
    let mask := fun b u => joinMask (bits (C b)) u
    let D := fun b u i => Affinity.relativeEntropy
      (state P ρ (Function.update (mask b u) i true)) (state P ρ (mask b u))
    let meanD := average C l t D / average C l t (fun _ _ _ => 1) / Real.log 2
    let θ := (1-l)*t
    θ * deriv h l - c*Real.logb 2 p ≤ (A t-A 0)/(N*Real.log 2) ∧
      (θ-t*c)*meanD ≤ h (l+2*θ)-h (l+θ)+c*Real.logb 2 p := by
  intro h A mask D meanD θ
  let f := deficit P ρ
  let profile := mean f
  let mass := average C l t (fun _ _ _ => 1)
  have scale : 0 < (N:ℝ)*Real.log 2 := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos one_lt_two)
  have time : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,by linarith⟩
  have density : l ∈ Set.Icc (0:ℝ) 1 := ⟨hl.le,hl'.le⟩
  have hθ : 0 < θ := mul_pos (sub_pos.mpr hl') ht
  have cv := MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have upperDensity : l + θ ≤ 1 := by
    dsimp [θ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl'.le) (sub_nonneg.mpr time.2)]
  have tangent := cv.deriv_le_slope density (y := l+θ)
    ⟨by linarith,upperDensity⟩ (by linarith) (mean_hasDerivAt f l).differentiableAt
  change deriv profile l ≤ slope profile l (l+θ) at tangent
  rw [slope_def_field,add_sub_cancel_left,le_div_iff₀ hθ] at tangent
  have compare (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      0 ≤ A s-profile (l+(1-l)*s) ∧ A s-profile (l+(1-l)*s) ≤ (N*c)*Real.log p := by
    have hcs := coupling_mean P ρ C inc l s density hs
    exact ⟨hcs.1, hcs.2.trans (mul_le_mul_of_nonneg_right cost (Real.log_natCast_nonneg p))⟩
  have atZero := (compare 0 ⟨le_rfl,zero_le_one⟩).2
  have atOne : 0 ≤ A t-profile (l+θ) := (compare t time).1
  have atTwo := (compare (2*t) ⟨by linarith, ht'⟩).2
  rw [show (1-l)*(2*t)=2*θ by dsimp [θ]; ring] at atTwo
  simp only [mul_zero,add_zero] at atZero
  have normalizedSlope : deriv h l = deriv profile l / (N*Real.log 2) :=
    (((mean_hasDerivAt f l).differentiableAt.hasDerivAt).div_const _).deriv
  constructor
  · rw [normalizedSlope, Real.logb, le_div_iff₀ scale]
    field_simp
    nlinarith only [atZero,atOne,tangent]
  have completedConvex := SprinkledMask.convex f (fun b => bits (C b)) l density
    (MaskConvexity.deficit_supermodular P.U P.W P.card P.orth P.conj P.mul ρ)
  have second := completedConvex.deriv_le_slope time (y := 2*t) ⟨by linarith,ht'⟩
    (by linarith) (EnlargedContact.derivative f _ l t).differentiableAt
  change deriv A t ≤ slope A t (2*t) at second
  rw [slope_def_field,show 2*t-t=t by ring,le_div_iff₀ ht] at second
  have nonneg : 0 ≤ average C l t D := by
    suffices 0 ≤ average C l t D / (N:ℝ) by
      simpa using (le_div_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).mp this
    rw [← QueryLaw.sum]
    apply Finset.sum_nonneg
    intro a _
    have off : mask a.1 a.2.1 a.2.2.val = false := a.2.2.property
    apply mul_nonneg (QueryLaw.weight_pos C density time a)
    have adj := (MaskLipschitz.adjacent P.U P.W P.card P.orth P.conj
      (mask a.1 a.2.1) a.2.2.val ρ).1
    simp only [← off,Function.update_eq_self] at adj
    rw [show D a.1 a.2.1 a.2.2.val = _ from eligible_identity P ρ _ _ off]
    dsimp only [deficit,state]
    linarith only [adj]
  have avgD : average C l t D = (1-t)*deriv A t := relative_entropy P ρ C l t
  have massBound := mass_lower_mean C (N*c) l t inc cost time.2
  have scaled := mul_le_mul_of_nonneg_right massBound (div_nonneg nonneg hasQuery.le)
  change (1-t)*((N:ℝ)*(1-l)-N*c)*(average C l t D/mass) ≤ mass*(average C l t D/mass) at scaled
  have cancel : mass*(average C l t D/mass) = average C l t D := by
    field_simp [show mass ≠ 0 from hasQuery.ne']
  rw [cancel,avgD] at scaled
  have timeLeft : 0 < 1-t := by linarith
  have weighted : ((N:ℝ)*(1-l)-N*c)*((1-t)*deriv A t/mass) ≤ deriv A t := by
    apply (mul_le_mul_iff_of_pos_left timeLeft).mp
    rwa [← mul_assoc]
  have bound := mul_le_mul_of_nonneg_left weighted ht.le
  have raw : (θ-t*c)*(average C l t D/mass)*N ≤
      profile (l+2*θ)-profile (l+θ)+(N*c)*Real.log p := by
    rw [avgD]
    dsimp only [θ]
    nlinarith only [bound,second,atOne,atTwo]
  change (θ-t*c)*(average C l t D/mass/Real.log 2) ≤
    profile (l+2*θ)/(N*Real.log 2)-profile (l+θ)/(N*Real.log 2)+c*Real.logb 2 p
  rw [Real.logb]
  apply (mul_le_mul_iff_of_pos_right scale).mp
  convert raw using 1 <;> field_simp
