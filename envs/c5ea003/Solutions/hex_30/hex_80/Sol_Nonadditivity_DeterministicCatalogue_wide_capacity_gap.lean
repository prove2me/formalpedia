-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.wide_capacity_gap
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:34.640903+00:00
-- url     : https://prove2.me/submissions/25169419-3bff-4543-9039-766356d7e6fa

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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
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
import Mathlib.LinearAlgebra.Matrix.Reindex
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
import Theorems.hex_37.hex_71.Thm_Nonadditivity_DeterministicCatalogue_current_exceptional_fraction
import Theorems.hex_88.hex_c3.Thm_Nonadditivity_DeterministicCatalogue_current_filtered_size
import Theorems.hex_37.hex_83.Thm_Nonadditivity_DeterministicCatalogue_current_presentation
import Theorems.hex_5d.hex_4d.Thm_Nonadditivity_DeterministicCatalogue_ordered_pair_input_cost
import Theorems.hex_d3.hex_ad.Thm_Nonadditivity_DeterministicCatalogue_product_bell
import Theorems.hex_01.hex_47.Thm_Nonadditivity_DeterministicCatalogue_sharp_catalogue_charge
import Theorems.hex_f0.hex_98.Thm_Nonadditivity_DeterministicCatalogue_sharp_dilation_rate
import Theorems.hex_9d.hex_e2.Thm_Nonadditivity_DeterministicCatalogue_wide_passing_mask_rate
import Theorems.hex_1c.hex_0e.Thm_Nonadditivity_DeterministicCatalogue_wide_width_scale
import Theorems.hex_e3.hex_15.Thm_Nonadditivity_OneShotParameters_wide_parameters

namespace Nonadditivity.SMFiniteCompletion
end Nonadditivity.SMFiniteCompletion

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix







theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))

theorem width_maximal {p H h : ℕ} (hp : 3 ≤ p) (hh : period p h ≤ (2*H).sqrt) :
    h ≤ halfWidth p H := by
  apply Nat.le_findGreatest (P := fun x => period p x ≤ (2*H).sqrt) _ hh
  by_cases hz : h = 0
  · simp [hz]
  · have ha : count p h ≤ period p h := by
      unfold period
      simpa using Nat.mul_le_mul_right (count p h) (show 1 ≤ 2*h by omega)
    have he := Nat.le_log_of_pow_le (b := 2) (by decide)
      ((count_lower p hp h).trans (ha.trans (hh.trans (Nat.sqrt_le_self _))))
    omega

/-- Every prescribed catalogue width eventually fits. -/
theorem width_eventually {p H h : ℕ} (hp : 3 ≤ p) (large : (period p h)^2 ≤ 2*H) :
    h ≤ halfWidth p H := width_maximal hp (Nat.le_sqrt'.2 large)















variable (p : ℕ) [Fact p.Prime]






























end Nonadditivity.DeterministicCatalogue

/-! Bit accounting for the deterministic catalogue, with separate code lengths. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

/-- An estimate at independently chosen positive blocklengths passes to the
sum of the two regularized Holevo capacities. Index zero denotes one use. -/
theorem regularized_gap_of_independent_lengths (P Q : FiniteQuantumChannel)
    {gap bell : ℝ}
    (h : ∀ r s, normalizedPowerHolevo P.channel r +
      normalizedPowerHolevo Q.channel s + gap ≤ bell) :
    P.regularizedHolevo + Q.regularizedHolevo + gap ≤ bell := by
  have hQ (r : ℕ) : Q.regularizedHolevo ≤ bell - gap - normalizedPowerHolevo P.channel r := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨s, rfl⟩
    linarith [h r s]
  have hP : P.regularizedHolevo ≤ bell - gap - Q.regularizedHolevo := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r, rfl⟩
    linarith [hQ r]
  linarith

end Nonadditivity.DeterministicCatalogue

end

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]







theorem current_partition (p H : ℕ) [Fact p.Prime] (α l : ℝ) :
    currentKept p H α l + currentExceptional p H α l = 2*H := by
  simpa [currentKept,currentExceptional] using card_filter_add_card_filter_not (s:=univ)
    (sitePasses p H (CurrentPasses α l))













/-- Select the same ordered schedule at either stated threshold. -/
theorem selected_current_width (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    2*sharpHalfWidth p ≤ 2*halfWidth p H := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  exact Nat.mul_le_mul_left 2 (width_eventually three size)



theorem current_good_positive (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) : 0 < currentKept p H α l := by
  have ⟨mpos,h⟩ := current_exceptional_fraction big size ha hl
  have large := (wide_width_scale big (selected_current_width big size)).2.2
  have root : 20 ≤ Real.sqrt ((2*halfWidth p H:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast large)
  by_contra! empty
  have eq : currentExceptional p H α l = 2*H := by have := current_partition p H α l; omega
  rw [eq,div_self (by exact_mod_cast mpos.ne')] at h
  have bad := (le_div_iff₀ (by linarith only [root])).mp h
  linarith only [root,bad]

end Nonadditivity.DeterministicCatalogue

end

/-! Evaluate the rates of both fixed channels, including exceptional blocks
and padding, before separately taking the two capacity suprema. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo
variable {p H : ℕ} [Fact p.Prime]

theorem solution (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) :
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo]) (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H:ℕ)
    let bell := m*(q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p))
    P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤ bell ∧
      bell ≤ (tensorChannel P Q).chi := by
  intro xs P Q m bell
  let h := halfWidth p H
  let b := 2*h
  let R := q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p)
  let E : ℝ := currentExceptional p H q.u q.l
  let G : ℝ := currentKept p H q.u q.l
  let bad := currentBlockBad (p:=p) q.u q.l
  let keep := xs.filter (fun a => !bad a)
  have ha : q.u ∈ Set.Icc 0 1 := ⟨q.u_pos.le,q.u_lt_one.le⟩
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo],by linarith only [q.retention_hi]⟩
  have width := selected_current_width big size
  have wide : 1<h := by have := (wide_width_scale big width).2.2; dsimp [h]; omega
  have ⟨mpos,count⟩ := current_exceptional_fraction big size ha hl
  have part : G+E=m := by
    dsimp only [G,E,m]
    exact_mod_cast current_partition p H q.u q.l
  have gpos := current_good_positive big size ha hl
  obtain ⟨n,A,he,pass,ns⟩ := current_presentation H wide q.u q.l
  change keep = _ at he
  change n*b = currentKept p H q.u q.l at ns
  have hn : 0<n := by by_contra! empty; simp [show n=0 by omega] at ns; omega
  have hR : 0 ≤ R := by
    have W := (OneShotParameters.wide_parameters q big).1
    exact mul_nonneg hl.1 W.le
  refine ⟨?_,by simpa only [xs,ordered_size] using product_bell xs two q.l hl.1 hl.2⟩
  apply regularized_gap_of_independent_lengths
  intro r s
  let good := normalizedPowerHolevo (maskProduct keep two q.l hl.1 hl.2).channel r +
    normalizedPowerHolevo (dilationProduct keep two).channel s
  have passing : good ≤ (m-E)*(R+2*(4*QIT.log2 p/Real.sqrt (b:ℝ))-sharpShortfall p) := by
    have mask := wide_passing_mask_rate two q big width hn A pass r
    have dil := sharp_dilation_rate two q (by omega : 0<h) A (fun j => (pass j).1) s
    dsimp only [good]
    rw [he]
    have multiply : ((n*b:ℕ):ℝ)=m-E := by
      rw [ns]; change G=m-E; linarith only [part]
    apply (add_le_add mask dil).trans_eq
    change ((n*b:ℕ):ℝ)*_+((n*b:ℕ):ℝ)*_ = _
    rw [multiply]
    dsimp only [R,b,h]
    push_cast
    ring
  have exceptional := ordered_pair_input_cost xs bad two q.l hl.1 hl.2 r s
  rw [show ((xs.filter bad).map WeylBlock.size).sum = _ from current_filtered_size H wide q.u q.l] at exceptional
  have hm : 0 < m := Nat.cast_pos.mpr mpos
  exact sharp_catalogue_charge big width hm.le (Nat.cast_nonneg _) hR
    ((div_le_iff₀ hm).mp count) passing exceptional
