-- Prove2me | solution 1 for Nonadditivity.CatalogueBridge.flatRates
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:26.019486+00:00
-- url     : https://prove2.me/submissions/b9bec0b8-974f-41b8-b1e8-fd7d60fdf397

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
import Definitions.hex_9c.hex_d5.Def_CapacityGap_OneShotPhysicalCode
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
import Mathlib.Data.Matrix.Mul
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
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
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
import Theorems.hex_5f.hex_e7.Thm_Nonadditivity_DeterministicCatalogue_product_dimensions
import Theorems.hex_30.hex_80.Thm_Nonadditivity_DeterministicCatalogue_wide_capacity_gap
import Theorems.hex_23.hex_63.Thm_Nonadditivity_DeterministicCatalogue_wide_width_range
import Theorems.hex_82.hex_7a.Thm_Nonadditivity_RegularizedHolevo_normalizedPowerHolevo_le

namespace Nonadditivity.SMFiniteCompletion
end Nonadditivity.SMFiniteCompletion

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-!
# Regularized Holevo supremum of actual tensor powers

`positiveTensorPower T n` is the actual Kraus tensor power with `n+1` uses.
Its first two powers are literally `T` and `T.tensor T`; no basis invariance
or assumed tensor-product information law is needed to identify them.
The supremum contains every positive integer number of uses, not a subsequence.

This is a regularized Holevo supremum. No operational coding theorem or
identification with operational classical capacity is asserted here.
-/

noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.ActualConsequences
open scoped Matrix ComplexOrder BigOperators

universe u

























end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo







theorem normalizedPowerHolevo_bddAbove (T : FiniteQuantumChannel) :
    BddAbove (Set.range (normalizedPowerHolevo T.channel)) := by
  refine ⟨Nonadditivity.Scalar.log2 (Fintype.card T.Output), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact normalizedPowerHolevo_le T.channel n

theorem normalizedPowerHolevo_le_regularized (T : FiniteQuantumChannel) (n : ℕ) :
    normalizedPowerHolevo T.channel n ≤ T.regularizedHolevo :=
  le_csSup T.normalizedPowerHolevo_bddAbove ⟨n, rfl⟩













end Nonadditivity.ActualConsequences.FiniteQuantumChannel

namespace Nonadditivity.ActualConsequences

open Filter Topology











end Nonadditivity.ActualConsequences

end

/-! Actual channel products in the fixed coordinate order of the entry oracle. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset ActualConsequences Channels Operational RegularizedHolevo
open scoped Classical

variable {p : ℕ} [Fact p.Prime]







theorem ordered_dimensions (p H : ℕ) [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let X := orderedBlocks p H
    let P := maskProduct X two l lo hi
    let Q := dilationProduct X two
    Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
      Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H) := by
  simpa only [ordered_size] using product_dimensions (orderedBlocks p H) two l lo hi

end Nonadditivity.DeterministicCatalogue

end

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
variable {p : ℕ} [Fact p.Prime]

private theorem input_counts_equal (xs : List (WeylBlock p)) (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    Fintype.card (maskProduct xs two l lo hi).Input = Fintype.card (dilationProduct xs two).Input := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Fintype.card ((x.mask two l lo hi).Input × (maskProduct xs two l lo hi).Input) =
      Fintype.card ((x.dilation two).Input × (dilationProduct xs two).Input)
    simp only [Fintype.card_prod, ih]
    rfl

/-- Each of the two separately defined channel inputs has exactly p^H levels. -/
theorem ordered_input_dimensions (p H : ℕ) [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let xs := orderedBlocks p H
    Fintype.card (maskProduct xs two l lo hi).Input = p^H ∧
      Fintype.card (dilationProduct xs two).Input = p^H := by
  intro xs
  have eq := input_counts_equal xs two l lo hi
  have count := (ordered_dimensions p H two l lo hi).1
  change Fintype.card ((maskProduct xs two l lo hi).Input × (dilationProduct xs two).Input) = _ at count
  rw [Fintype.card_prod, ←eq, ←sq, mul_comm 2 H, pow_mul] at count
  have each := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp count
  exact ⟨each,eq.symm.trans each⟩

end Nonadditivity.DeterministicCatalogue

end

noncomputable section
namespace Nonadditivity.DeterministicCatalogue



/-- Periods are monotone because a catalogue at a larger width has at least as many entries. -/
theorem catalogue_period_mono {p : ℕ} (hp : 3 ≤ p) : Monotone (period p) := by
  have step (h : ℕ) : count p h ≤ count p (h+1) := by
    rw [count]
    have fac : 1 ≤ p^(2*h+1)-1 := by
      have := le_self_pow₀ (by omega : 1 ≤ p) (by omega : 2*h+1 ≠ 0)
      omega
    exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans
      (Nat.le_mul_of_pos_right _ fac)
  intro i j h
  exact Nat.mul_le_mul (by omega : 2*i ≤ 2*j) (monotone_nat_of_le_succ step h)

end Nonadditivity.DeterministicCatalogue

end

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Powers of ℓ grow at most as exp((ℓ−336)/2) after normalization
at the endpoint. This avoids estimating the derivative of a logarithm. -/
private theorem monomial {ℓ c : ℝ} (n : ℕ) (degree : (n:ℝ) ≤ 168) (hℓ : 336 ≤ ℓ)
    (base : c*336^n ≤ Real.exp 168) : c*ℓ^n ≤ Real.exp (ℓ/2) := by
  let a := (ℓ-336)/336
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have r : ℓ/336 ≤ Real.exp a := by
    calc
      _ = a+1 := by dsimp [a]; ring
      _ ≤ _ := Real.add_one_le_exp a
  have gr := pow_le_pow_left₀ (by positivity : 0 ≤ ℓ/336) r n
  rw [←Real.exp_nat_mul] at gr
  have growth : (ℓ/336)^n ≤ Real.exp ((ℓ-336)/2) := by
    apply gr.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right degree ha
    dsimp only [a] at h ⊢
    linarith only [h]
  calc
    c*ℓ^n = (c*336^n)*(ℓ/336)^n := by rw [div_pow]; field_simp
    _ ≤ Real.exp 168 * Real.exp ((ℓ-336)/2) :=
      mul_le_mul base growth (pow_nonneg (by positivity) _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

private theorem exp168 : (2.718:ℝ)^168 ≤ Real.exp 168 := by
  have h := pow_le_pow_left₀ (by norm_num : 0≤(2.718:ℝ))
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 168
  rw [←Real.exp_nat_mul] at h
  simpa only [mul_one,Nat.cast_ofNat] using h



private theorem width_monomial {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    128*Real.log p*(10^6*Real.log p)^8 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  have h := monomial (ℓ:=Real.log p) (c:=128*(10^6:ℝ)^8) 9 (by norm_num) big
    ((by norm_num : 128*(10^6:ℝ)^8*336^9 ≤ 2.718^168).trans exp168)
  convert h using 1; ring

/-- The quantitative comparison in S4 yields a margin of 128 ln p/p. -/
theorem wide_shortfall_scale {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    128*Real.log (p:ℝ)/(p:ℝ) ≤ sharpShortfall p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0 < Real.log (p:ℝ) := by linarith
  have root := Real.sqrt_pos.mpr hp
  have den : 0 < Real.sqrt p * (10^6*Real.log p)^8 := by positivity
  rw [sharpShortfall,←one_div,div_le_div_iff₀ hp den,one_mul]
  have h := mul_le_mul_of_nonneg_right (width_monomial hp big) root.le
  rw [Real.mul_self_sqrt hp.le] at h
  convert h using 1; ring

theorem wide_double_shortfall {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2/(p:ℝ) ≤ sharpShortfall p := (div_le_div_of_nonneg_right
      (by linarith only [big]) (Nat.cast_nonneg _)).trans (wide_shortfall_scale big)









theorem wide_half_width_le_letter {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpHalfWidth p ≤ (p^2+1)/2 := by
  have h := (wide_width_range big).1
  omega

theorem wide_threshold_le_letter {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpThresholdSize p ≤ letterThresholdSize p := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by
    exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  exact Nat.pow_le_pow_left (catalogue_period_mono three (wide_half_width_le_letter big)) 2



end Nonadditivity.DeterministicCatalogue

end

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- Supplemental Theorem S16 at the sharper sufficient width, for independent blocklengths. -/
theorem catalogue_all_blocklengths (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let bell := m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p))
    ((Fintype.card P.Input = p^H ∧ Fintype.card Q.Input = p^H) ∧
     Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
     Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H)) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P.channel r + normalizedPowerHolevo Q.channel s +
      m*sharpShortfall p/2 ≤ bell) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi := by
  intro q two xs P Q m bell
  have rates := wide_capacity_gap big size two q
  change P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi at rates
  refine ⟨⟨ordered_input_dimensions p H two q.l _ _, ordered_dimensions p H two q.l _ _⟩, ?_, rates⟩
  intro r s
  exact (add_le_add_left (add_le_add (P.normalizedPowerHolevo_le_regularized r)
    (Q.normalizedPowerHolevo_le_regularized s)) _).trans rates.1



end Nonadditivity.DeterministicCatalogue

end

open Nonadditivity
open ActualConsequences DeterministicCatalogue Operational RegularizedHolevo

theorem solution {p H : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (size : (period p ((p^2+1)/2))^2 ≤ 2*H)
    (P Q : FiniteQuantumChannel) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two := odd_characteristic big
    let xs := orderedBlocks p H
    Relabel P (maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])) →
    Relabel Q (dilationProduct xs two) →
    let m : ℝ := (2*H : ℕ)
    let bell := m*(q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p))
    P.regularizedHolevo + Q.regularizedHolevo + m*(1/(p:ℝ)) ≤ bell ∧
      ∀ r s : ℕ, normalizedPowerHolevo P.channel r + normalizedPowerHolevo Q.channel s +
        m/(2*(p:ℝ)) ≤ bell := by
  intro q two xs rp rq m bell
  have eP := Nonadditivity.DeterministicCatalogue.Relabel.capacity_eq rp
  have eQ := Nonadditivity.DeterministicCatalogue.Relabel.capacity_eq rq
  have full := (catalogue_all_blocklengths p H big ((wide_threshold_le_letter big).trans size)).2.2.1
  have scale := wide_double_shortfall (p:=p) big
  have hm : 0 ≤ m := Nat.cast_nonneg (2*H)
  have large : m*(1/(p:ℝ)) ≤ m*sharpShortfall p/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left scale hm,show m*(2/(p:ℝ))=2*(m*(1/(p:ℝ))) by ring]
  have rate : P.regularizedHolevo + Q.regularizedHolevo + m*(1/(p:ℝ)) ≤ bell := by
    rw [eP,eQ]
    exact (add_le_add_right large _).trans full
  refine ⟨rate, fun r s => ?_⟩
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hhalf : m/(2*(p:ℝ)) ≤ m*(1/(p:ℝ)) := by
    rw [one_div, ←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hm hp (by linarith)
  exact (add_le_add (add_le_add (P.normalizedPowerHolevo_le_regularized r)
    (Q.normalizedPowerHolevo_le_regularized s)) hhalf).trans rate
