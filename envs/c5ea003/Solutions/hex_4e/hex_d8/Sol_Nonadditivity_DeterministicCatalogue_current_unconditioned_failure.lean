-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_unconditioned_failure
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:05.394181+00:00
-- url     : https://prove2.me/submissions/3e762fdd-ee1f-4f8f-865a-be41fea0e535

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_61.hex_a2.Def_CapacityGap_CatalogueCharacteristic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_9d.hex_9e.Thm_Nonadditivity_DeterministicCatalogue_sharp_norm_failure
import Theorems.hex_4f.hex_74.Thm_Nonadditivity_NonadditiveList_weighted_exceptional_fraction
import Theorems.hex_09.hex_0b.Thm_Nonadditivity_NonadditiveMeanRadicalProbability_finite_bound

/-! The one-use mean-radical predicate of admissibility holds with probability
tending to one, along all dimensions and uniformly in the Bernoulli density. -/

noncomputable section
namespace Nonadditivity.NonadditiveMeanRadicalProbability
open Finset Filter RandomForm
open scoped Classical Topology









theorem mem_good {p m : ℕ} [Fact p.Prime] {J : Forms p m} {l : ℝ} :
    J ∈ good p m l ↔ meanRadical J l ≤ Real.sqrt m := by simp [good]



private theorem dimension_le {m : ℕ} (hm : 400 ≤ m) : m ≤ 5*(m.sqrt/2)^2 := by
  let k := m.sqrt/2
  have hs : 20 ≤ m.sqrt := Nat.le_sqrt'.2 hm
  have hk : 10 ≤ k := by dsimp only [k]; omega
  have hroot : m.sqrt+1 ≤ 2*k+2 := by dsimp only [k]; omega
  have hpow := Nat.pow_le_pow_left hroot 2
  apply (Nat.lt_succ_sqrt' m).le.trans (hpow.trans ?_)
  change (2*k+2)^2 ≤ 5*k^2
  nlinarith only [Nat.mul_le_mul_right k hk,hk]

/-- A geometric upper bound using the same constants at every dimension. -/
theorem geometric_bound (p m : ℕ) [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    (hm : 400 ≤ m) {l : ℝ} (hl : l ∈ Set.Icc 0 1) :
    exceptionalFraction p m l ≤ (32768/(p:ℝ))^((m.sqrt/2)^2) := by
  let k := m.sqrt/2
  have hpow : (8:ℝ)^m ≤ (8:ℝ)^(5*k^2) := pow_le_pow_right₀ (by norm_num) (dimension_le hm)
  apply (finite_bound p m h₂ hl).trans
  calc
    _ ≤ (8:ℝ)^(5*k^2)/(p:ℝ)^(k^2) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [pow_mul,div_pow]; norm_num [k]



end Nonadditivity.NonadditiveMeanRadicalProbability

end

/-! Count the union of the norm, mask-completion and list failures under
conditioning on nonsingularity. The application supplies the norm tail. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

private theorem inv_two_pow_le_width {b : ℕ} (hb : 0 < b) :
    ((2 : ℝ)^b)⁻¹ ≤ (b : ℝ)⁻¹ := by
  have bound := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) b
  norm_num at bound
  exact inv_anti₀ (by exact_mod_cast hb) (by linarith)





end Nonadditivity.DeterministicCatalogue

end

/-! Count the union of the norm, mask-completion and list failures under
conditioning on nonsingularity. The application supplies the norm tail. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

theorem solution {p b : ℕ} [Fact p.Prime]
    (big : 336 ≤ Real.log (p:ℝ)) (large : 400 ≤ b) (even : Even b)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)).card:ℝ) /
      Fintype.card (Forms p b)) ≤ 3*(b:ℝ)⁻¹ := by
  classical
  let A := univ.filter (fun J : Forms p b => sharpNormThreshold p b α ≤ ‖RandomMoment.radialOperator J α‖)
  let B := (NonadditiveMeanRadicalProbability.good p b l)ᶜ
  let C := NonadditiveList.weightedExceptional p b
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 10^8 ≤ (p:ℝ) := by
    have expo := Real.pow_div_factorial_le_exp (Real.log (p:ℝ)) (by linarith only [big]) 5
    rw [Real.exp_log ppos] at expo
    norm_num [Nat.factorial] at expo
    nlinarith only [expo, pow_le_pow_left₀ (by norm_num : 0 ≤ (336:ℝ)) big 5]
  have bpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have invb := inv_two_pow_le_width (show 0 < b by omega)
  have aFrac : (A.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (sharp_norm_failure even (by omega) ha).trans
    apply le_trans _ invb
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (2:ℝ) ≤ p) b).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have two := odd_characteristic big
  have bFrac : (B.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    let k := b.sqrt/2
    have hlarge : 20 ≤ b.sqrt := Nat.le_sqrt'.2 large
    have hk : 10 ≤ k := by dsimp [k]; omega
    have hroot : b.sqrt+1 ≤ 2*k+2 := by dsimp [k]; omega
    have bound : b ≤ 5*(k^2) := by
      apply (Nat.lt_succ_sqrt' b).le.trans ((Nat.pow_le_pow_left hroot 2).trans ?_)
      nlinarith only [Nat.mul_le_mul_right k hk, hk]
    apply (NonadditiveMeanRadicalProbability.geometric_bound p b two large hl).trans
    apply le_trans _ invb
    have base : 32768/(p:ℝ) ≤ ((2:ℝ)^5)⁻¹ := by
      apply (div_le_iff₀ ppos).2
      norm_num
      linarith only [huge]
    calc
      _ ≤ (((2:ℝ)^5)⁻¹)^(k^2) := pow_le_pow_left₀ (by positivity) base _
      _ = ((2:ℝ)^(5*(k^2)))⁻¹ := by rw [inv_pow, pow_mul]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) bound)
  have cFrac : (C.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (NonadditiveList.weighted_exceptional_fraction p b big).trans
    apply le_trans _ invb
    rw [show -10*(b:ℝ) = -((b:ℝ)*10) by ring, Real.exp_neg, Real.exp_nat_mul]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (10:ℝ)] : (2:ℝ) ≤ Real.exp 10) b
  let bad := univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)
  have sub : bad ⊆ (A ∪ B) ∪ C := by
    intro J h
    have no := (mem_filter.mp h).2
    by_contra miss
    simp only [mem_union,not_or] at miss
    apply no
    change _ ∧ _ ∧ _
    refine ⟨le_of_not_ge (fun hn => miss.1.1 (mem_filter.mpr ⟨mem_univ _,hn⟩)), ?_, ?_⟩
    · exact NonadditiveMeanRadicalProbability.mem_good.mp (not_not.mp (fun ng => miss.1.2 (mem_compl.mpr ng)))
    · by_contra fail
      exact miss.2 (mem_filter.mpr ⟨mem_univ _,fail⟩)
  have bound : bad.card ≤ A.card + B.card + C.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _))
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ := by
    have H := div_le_div_of_nonneg_right (Nat.cast_le.mpr bound : (bad.card:ℝ) ≤ _) totalpos.le
    push_cast at H
    rw [add_div,add_div] at H
    linarith only [H,aFrac,bFrac,cFrac]
  exact sumFrac
