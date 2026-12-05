-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.wide_irregular_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:22.264952+00:00
-- url     : https://prove2.me/submissions/13593218-0085-40bc-8760-d4e99c6baa6d

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_6b.hex_e8.Def_CapacityGap_CatalogueWideIrregular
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Nat.Prime.Infinite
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
import Theorems.hex_39.hex_6b.Thm_Nonadditivity_MaskCounts_tail
import Theorems.hex_1e.hex_01.Thm_Nonadditivity_MaskDerivative_mean_union
import Theorems.hex_70.hex_56.Thm_Nonadditivity_QualitativeParameters_wide_channel_parameters
import Theorems.hex_5e.hex_97.Thm_Nonadditivity_RegularMasks_counts

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool




theorem count_eq_card (b : Mask) : count b = (univ.filter (fun i => b i=true)).card := by
  simp [count,indicator]













end Nonadditivity.MaskCounts

end

/-! The proportion of exceptional blocks is controlled by one-block
Bernoulli variances, even when the number of channel uses is unbounded. -/
noncomputable section
namespace Nonadditivity.RegularMasks
open MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool





theorem complement (f : Mask → ℝ) (v : ℝ) : mean (fun b => f (flip b)) v = mean f (1-v) := by
  let E : Mask ≃ Mask := ⟨flip,flip,fun b => by funext i; simp [flip],fun b => by funext i; simp [flip]⟩
  unfold mean
  rw [← E.sum_comp (fun b => (∏ i,bit v (b i))*f (flip b))]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ i,bit v (!(b i))) * f (flip (flip b)) = _
  rw [show flip (flip b)=b by funext i; simp [flip]]
  congr 1
  apply prod_congr rfl
  intro i _
  cases h : b i <;> simp [bit]

theorem query_law (f : Mask → ℝ) (l t : ℝ) :
    mean (fun b => mean (fun c => f (query b c)) t) l = mean f ((1-l)*(1-t)) := by
  change mean (fun b => mean (fun c => (fun z => f (flip z)) (fun i => b i || c i)) t) l = _
  rw [mean_union (fun z => f (flip z)) l t,complement]
  congr 1
  ring

theorem added_law (f : Mask → ℝ) (l t : ℝ) :
    mean (fun b => mean (fun c => f (added b c)) t) l = mean f ((1-l)*t) := by
  have inner (b : Mask) : mean (fun c => f (added b c)) t = mean (fun c => f (query b c)) (1-t) :=
    complement (fun c => f (query b c)) t
  simp_rw [inner]
  rw [query_law]
  congr 1
  ring



theorem positions_query (b c : Mask) : SchurRectangle.positions (color b c) 2 = sites (query b c) := by
  ext i
  cases h : b i <;> cases hc : c i <;> simp [color,SchurRectangle.positions,sites,query,flip,joinMask,h,hc]

theorem positions_added (b c : Mask) : SchurRectangle.positions (color b c) 1 = sites (added b c) := by
  ext i
  cases h : b i <;> cases hc : c i <;> simp [color,SchurRectangle.positions,sites,added,flip,joinMask,h,hc]











end Nonadditivity.RegularMasks

end

/-! Each channel use has its original one-block mask law inside arbitrarily
many uses. This computes the expected fraction of exceptional blocks. -/
noncomputable section
namespace Nonadditivity.BlockAveraging
open Finset MaskDerivative RegularMasks
variable {n m : ℕ}











theorem joint_marginal (f : (Fin m → Bool) → (Fin m → Bool) → ℝ) (j : Fin n) (l t : ℝ) :
    joint l t (fun b c => f (rows n m b j) (rows n m c j)) = joint l t f := by
  have inner (b : Fin (n*m) → Bool) := marginal (f (rows n m b j)) j t
  unfold joint
  simp_rw [inner]
  exact marginal (fun b => mean (f b) t) j l



end Nonadditivity.BlockAveraging

end

/-! Linearity and normalization of the joint mask and restoration law. -/
noncomputable section
namespace Nonadditivity.IntegratedRecovery
open MaskDerivative RegularMasks

theorem joint_add {s : ℕ} (l t : ℝ) (f g : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => f b c+g b c) = joint l t f+joint l t g := by
  simp only [joint,mean,mul_add,Finset.sum_add_distrib]







end Nonadditivity.IntegratedRecovery

end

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

/-! Toss the restoration coins on the originally omitted sites. The two
resulting counts have exact Bernoulli marginals, and subsequent completion
removes at most as many queries as there are completion sites. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset SchurRectangle MaskCounts
open scoped Classical Matrix




private theorem local_irregular {m : ℕ} (hm : 0 < m) (C : Nonadditivity.DeterministicEntropy.Physical.Mask m → Finset (Fin m))
    (inc : ∀ b, sites b ⊆ C b) {l t : ℝ} (hl : l ∈ Set.Icc (1/2) 0.5001)
    (ht : 0 < t) (small : t ≤ 0.045) (cost : mean (NonadditiveMeanCore.added C) l ≤ Real.sqrt m) :
    RegularMasks.joint l t (Nonadditivity.DeterministicEntropy.Physical.irregularMask C t) ≤ 200/Real.sqrt m+10^6/(t*m) := by
  let M : ℝ := m
  have mp : 0 < M := Nat.cast_pos.mpr hm
  let q := (1-l)*(1-t)
  let u := (1-l)*t
  have hl' : l ∈ Set.Icc 0 1 := ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
  have ht' : t ∈ Set.Icc 0 1 := ⟨ht.le,by linarith only [small]⟩
  have qpos : q ∈ Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl'.2) (sub_nonneg.mpr ht'.2),
    mul_le_one₀ (by linarith only [hl'.1]) (sub_nonneg.mpr ht'.2) (by linarith only [ht'.1])⟩
  have upos : u ∈ Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl'.2) ht.le,
    mul_le_one₀ (by linarith only [hl'.1]) ht.le ht'.2⟩
  have qroom : 0.477 ≤ q := by
    dsimp [q]
    have := mul_le_mul (show 0.4999 ≤ 1-l by linarith only [hl.2])
      (show 0.955 ≤ 1-t by linarith only [small]) (by norm_num) (by linarith only [hl.2])
    linarith only [this]
  have uroom : u ≤ 0.5*t := mul_le_mul_of_nonneg_right (by linarith only [hl.1]) ht.le
  let Q (b : Nonadditivity.DeterministicEntropy.Physical.Mask m) : ℝ := if 0.002*M ≤ |count b-M*q| then 1 else 0
  let U (b : Nonadditivity.DeterministicEntropy.Physical.Mask m) : ℝ := if 0.001*t*M ≤ |count b-M*u| then 1 else 0
  let D (b : Nonadditivity.DeterministicEntropy.Physical.Mask m) := NonadditiveMeanCore.added C b/(0.005*M)
  have markov (b : Nonadditivity.DeterministicEntropy.Physical.Mask m) : 0 ≤ D b := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have point (b c : Nonadditivity.DeterministicEntropy.Physical.Mask m) : Nonadditivity.DeterministicEntropy.Physical.irregularMask C t b c ≤
      Q (RegularMasks.query b c)+U (RegularMasks.added b c)+D b := by
    have qn : 0 ≤ Q (RegularMasks.query b c) := by dsimp [Q]; split <;> norm_num
    have un : 0 ≤ U (RegularMasks.added b c) := by dsimp [U]; split <;> norm_num
    have one : Nonadditivity.DeterministicEntropy.Physical.irregularMask C t b c ≤ 1 := by dsimp [Nonadditivity.DeterministicEntropy.Physical.irregularMask]; split <;> norm_num
    by_cases qr : 0.002*M ≤ |count (RegularMasks.query b c)-M*q|
    · rw [show Q (RegularMasks.query b c)=1 by simp [Q,qr]]
      linarith only [one,un,markov b]
    by_cases ur : 0.001*t*M ≤ |count (RegularMasks.added b c)-M*u|
    · rw [show U (RegularMasks.added b c)=1 by simp [U,ur]]
      linarith only [one,qn,markov b]
    by_cases completion : 0.005*M ≤ NonadditiveMeanCore.added C b
    · have dge : 1 ≤ D b := (one_le_div (by positivity : 0 < 0.005*M)).mpr completion
      linarith only [one,qn,un,dge]
    have actual := RegularMasks.counts b c (C b) (inc b)
    have low : 0.47*M ≤ count (RegularMasks.query (bits (C b)) c) := by
      have after : count (RegularMasks.query b c)-NonadditiveMeanCore.added C b ≤
        count (RegularMasks.query (bits (C b)) c) := actual.1
      linarith only [after,(abs_lt.mp (lt_of_not_ge qr)).1,
        lt_of_not_ge completion,mul_le_mul_of_nonneg_left qroom mp.le]
    have high : count (RegularMasks.added (bits (C b)) c) ≤ 0.501*t*M := by
      linarith only [actual.2,(abs_lt.mp (lt_of_not_ge ur)).2,mul_le_mul_of_nonneg_left uroom mp.le]
    have good : Nonadditivity.DeterministicEntropy.Physical.irregularMask C t b c = 0 := by
      apply if_pos
      rw [RegularMasks.positions_query,RegularMasks.positions_added]
      exact ⟨by simpa only [count_eq_card,sites] using low, by simpa only [count_eq_card,sites] using high⟩
    rw [good]
    linarith only [qn,un,markov b]
  have tailQ : mean Q q ≤ 62500/M := by
    have raw := MaskCounts.tail (m:=m) qpos (show 0 < 0.002*M by positivity)
    change (0.002*M)^2*mean Q q ≤ M*q*(1-q) at raw
    have variance : M*q*(1-q) ≤ M/4 := by nlinarith only [mul_nonneg mp.le (sq_nonneg (q-0.5))]
    calc
      _ ≤ (M/4)/(0.002*M)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw,variance])
      _ = _ := by field_simp; ring
  have tailU : mean U u ≤ 500000/(t*M) := by
    have raw := MaskCounts.tail (m:=m) upos (show 0 < 0.001*t*M by positivity)
    change (0.001*t*M)^2*mean U u ≤ M*u*(1-u) at raw
    have variance : M*u*(1-u) ≤ M*(0.5*t) :=
      (mul_le_of_le_one_right (mul_nonneg mp.le upos.1) (by linarith only [upos.1])).trans
        (mul_le_mul_of_nonneg_left uroom mp.le)
    calc
      _ ≤ (M*(0.5*t))/(0.001*t*M)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw,variance])
      _ = _ := by field_simp; ring
  have completion : mean D l ≤ 200/Real.sqrt m := by
    have repr : mean D l = mean (NonadditiveMeanCore.added C) l/(0.005*M) := by
      simp only [D,mean,mul_div_assoc,Finset.sum_div]
    rw [repr]
    apply (div_le_div_of_nonneg_right cost (by positivity)).trans_eq
    field_simp [mp.ne',(Real.sqrt_pos.mpr mp).ne']
    nlinarith only [Real.sq_sqrt mp.le]
  have summ := MemoryBudget.mean_le hl' fun b => MemoryBudget.mean_le ht' (point b)
  change RegularMasks.joint l t (Nonadditivity.DeterministicEntropy.Physical.irregularMask C t) ≤
    RegularMasks.joint l t (fun b c => Q (RegularMasks.query b c)+U (RegularMasks.added b c)+D b) at summ
  rw [IntegratedRecovery.joint_add,IntegratedRecovery.joint_add] at summ
  have cq : RegularMasks.joint l t (fun b c => Q (RegularMasks.query b c)) = mean Q q :=
    RegularMasks.query_law Q l t
  have cu : RegularMasks.joint l t (fun b c => U (RegularMasks.added b c)) = mean U u :=
    RegularMasks.added_law U l t
  have cd : RegularMasks.joint l t (fun b (_ : Nonadditivity.DeterministicEntropy.Physical.Mask m) => D b) = mean D l := by
    simp only [RegularMasks.joint,mean,← sum_mul,MaskCounts.normalized,one_mul]
  rw [cq,cu,cd] at summ
  have combine : 62500/M+500000/(t*M) ≤ 10^6/(t*M) := by
    field_simp [mp.ne',ht.ne']
    nlinarith only [small,mp.le, mul_le_mul_of_nonneg_right small mp.le]
  linarith only [summ,tailQ,tailU,completion,combine]



end Nonadditivity.DeterministicEntropy.Physical

end

/-! Toss the restoration coins on the originally omitted sites. The two
resulting counts have exact Bernoulli marginals, and subsequent completion
removes at most as many queries as there are completion sites. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset SchurRectangle MaskCounts
open scoped Classical Matrix

theorem solution {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
    (hm : 0<m) (hn : 0<n) (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (cost : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m) :
    let t := 15/Q.L
    RegularMasks.joint Q.l t (fun b c => ((currentRegularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ) ≤
      200/Real.sqrt m+10^6/(t*m) := by
  intro t
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have ts : t≤0.045 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have prm := QualitativeParameters.wide_channel_parameters Q big
  let bad j := Nonadditivity.DeterministicEntropy.Physical.irregularMask (A j).C t
  let total := fun b c => ∑ j : Fin n, bad j (sectionMask b j) (sectionMask c j)
  have count (b c : Nonadditivity.DeterministicEntropy.Physical.Mask (n*m)) : (↑(currentRegularBlocks A t b c)ᶜ.card : ℝ) = total b c := by
    rw [show ((currentRegularBlocks A t b c)ᶜ.card:ℝ) =
      ∑ j, if j∈(currentRegularBlocks A t b c)ᶜ then (1:ℝ) else 0 from by
        rw [sum_boole,filter_mem_eq_inter,univ_inter]]
    apply sum_congr rfl
    intro j _
    simp only [bad,Nonadditivity.DeterministicEntropy.Physical.irregularMask,currentRegularBlocks,mem_compl,mem_filter,mem_univ,true_and,ite_not]
    rfl
  have commute {k : ℕ} (v : ℝ) (g : Fin n → Nonadditivity.DeterministicEntropy.Physical.Mask k → ℝ) :
      mean (fun b => ∑ j, g j b) v = ∑ j, mean (g j) v := by
    simp only [mean,mul_sum]; rw [sum_comm]
  have sumLaw : RegularMasks.joint Q.l t total = ∑ j, RegularMasks.joint Q.l t (bad j) := by
    dsimp only [RegularMasks.joint,total]
    simp_rw [commute]
    apply sum_congr rfl
    intro j _
    exact BlockAveraging.joint_marginal (bad j) j Q.l t
  simp_rw [count]
  rw [sumLaw,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)]
  calc
    _ ≤ ∑ _ : Fin n, (200/Real.sqrt m+10^6/(t*m)) := sum_le_sum fun j _ =>
      local_irregular hm (A j).C (A j).contains ⟨prm.1,prm.2.1⟩ tp ts (cost j)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
