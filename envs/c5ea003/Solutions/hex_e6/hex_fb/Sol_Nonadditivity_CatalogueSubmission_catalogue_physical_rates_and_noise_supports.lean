-- Prove2me | solution 1 for Nonadditivity.CatalogueSubmission.catalogue_physical_rates_and_noise_supports
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:01.12112+00:00
-- url     : https://prove2.me/submissions/060dd393-c24b-4241-95fe-939229ea0797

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
import Definitions.hex_af.hex_8b.Def_CatalogueBridge
import Mathlib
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
import Theorems.hex_88.hex_56.Thm_Nonadditivity_BellReadout_manuscript_readout_bound
import Theorems.hex_ab.hex_8c.Thm_Nonadditivity_CatalogueAudit_flat_channel_law
import Theorems.hex_8d.hex_84.Thm_Nonadditivity_CatalogueBridge_cataloguePhysicalPair
import Theorems.hex_a8.hex_4e.Thm_Nonadditivity_CatalogueBridge_flatEntropy
import Theorems.hex_cc.hex_5f.Thm_Nonadditivity_CatalogueBridge_flatNoiseBudget
import Theorems.hex_ca.hex_f9.Thm_Nonadditivity_CatalogueBridge_flatRates
import Theorems.hex_c2.hex_eb.Thm_Nonadditivity_DeterministicCatalogue_catalogue_rounding
import Theorems.hex_23.hex_63.Thm_Nonadditivity_DeterministicCatalogue_wide_width_range
import Theorems.hex_fc.hex_91.Thm_Nonadditivity_Dilation_bell_output_law
import Theorems.hex_6f.hex_5a.Thm_Nonadditivity_Dilation_readoutLaw_information
import Theorems.hex_82.hex_7a.Thm_Nonadditivity_RegularizedHolevo_normalizedPowerHolevo_le

section NativeEstimates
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



theorem chi_le_regularizedHolevo (T : FiniteQuantumChannel) : T.chi ≤ T.regularizedHolevo := by
  simpa only [normalizedPowerHolevo_zero, chi] using T.normalizedPowerHolevo_le_regularized 0









end Nonadditivity.ActualConsequences.FiniteQuantumChannel

namespace Nonadditivity.ActualConsequences

open Filter Topology











end Nonadditivity.ActualConsequences

end

/-! Joint Bell encoding for the mask and multiplier channels. Conditional on the
public mask and multipliers the Bell-label error is uniform on a product set. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h

















/-- Each public multiplier specifies a set of exactly \(h\) possible errors on
a retained coordinate. The displaced Bell ensemble achieves the associated
rate with an arbitrary orthogonal projective Weyl representation. -/
theorem bell_lower (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    (m : ℝ) * l * Real.log ((p : ℝ) / h) ≤
      ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).holevo := by
  let S := Nonadditivity.Dilation.groupedPair l hl hl' hh U
  let f := (Equiv.refl (M × F)).prodCongr e
  have eq : (readoutChannel l hl hl' hh U e).holevo =
      ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).holevo :=
    (KrausChannel.holevo_reindex S (Equiv.refl _) f).trans (KrausChannel.holevo_reindex _ _ _)
  rw [← eq]
  exact BellReadout.manuscript_readout_bound _ (input W orth) (BellDecode.basis W orth e)
    l (prob F) (prob_sum _) (bellErrors hhp) hh (fun A i => by simp [bellErrors])
    (bell_output_law U W hW phase mul unit adj orth e hh hhp l hl hl')



end Nonadditivity.Dilation

end

/-! Physical input bases and the Bell rate for a nonsingular form of any
even size. The coordinate pairing fixes the displacement for each noise label. -/

noncomputable section
namespace Nonadditivity.Dilation
open CoreTensor Channels
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))





variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (two : (2 : ZMod p) ≠ 0) (X : Representation B d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)



/-- A one-use Bell ensemble for the actual displacements associated with B. -/
theorem representation_bell (hh : 0 < Nat.sqrt p) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := (SprinklingChart.system B ha hn two X hd).U
    (m : ℝ)*l*Real.log ((p : ℝ)/Nat.sqrt p) ≤
      ((Flagged.maskChannel l lo hi U).tensor (partner hh U)).holevo := by
  let S := SprinklingChart.system B ha hn two X hd
  let W := fun y => (S.U y : Matrix d d ℂ)
  choose phase phase_unit mul using S.mul
  have adj (a : V) : (W a)ᴴ = W (-a) := by
    change (X.W (-DualMask.dual B hn a))ᴴ = X.W (-DualMask.dual B hn (-a))
    rw [← X.adjoint, map_neg]
  let e : (d × d) ≃ V := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  exact bell_lower S.U W (fun _ => rfl) phase mul phase_unit adj
    (displacement_orthogonal B ha hn X) e hh (Nat.sqrt_le_self p) l lo hi

end Nonadditivity.Dilation

end

noncomputable section
namespace Nonadditivity.Dilation
open ActualConsequences Channels RegularizedHolevo

/-- Joint input and output dimensions, counting all reported flags. -/
theorem register_dimensions (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    let d := Fin (p^(m/2))
    Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × ((Fin m → (ZMod p)ˣ) × d)) =
        (2*p*(p-1))^m := by
  obtain ⟨k, hk⟩ := hm
  have half : m/2 + m/2 = m := by omega
  have quantum : p^(m/2) * p^(m/2) = p^m := by rw [← pow_add, half]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, ZMod.card_units]
  refine ⟨quantum, ?_⟩
  rw [mul_pow, mul_pow, ← quantum]
  ac_rfl



end Nonadditivity.Dilation

end

namespace Nonadditivity.CatalogueBridge
open Channels
open scoped Matrix Classical
variable {p m h : ℕ} [Fact p.Prime]
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "G" => Fin m → ZMod p
local notation "F" => Fin m → (ZMod p)ˣ
local notation "M" => Fin m → Bool
variable (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))

theorem flat_mask_kraus (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)
    (x : Fin m → Bool × ZMod p) (b : M) (i j : d) :
    (Flagged.maskChannel l lo hi U).kraus x (b,i) j =
      if (Prod.fst ∘ x) = b then
        (Real.sqrt (∏ t, (if (x t).1 then l else 1-l) / (p : ℝ)) : ℂ) *
          (U (fun t => if (x t).1 then 0 else (x t).2) : Matrix d d ℂ) i j
      else 0 := by
  unfold Flagged.maskChannel Flagged.independentChannel
  rw [TensorFlags.flagged_kraus]
  split_ifs <;> rfl


theorem flat_dilation_kraus (hh : 0 < h) (x : F × (Fin m → Fin h)) (a : F) (i j : d) :
  (Dilation.partner hh U).kraus x (a,i) j =
    if x.1 = a then
      (Real.sqrt ((Fintype.card (F × (Fin m → Fin h)) : ℝ)⁻¹) : ℂ) *
      (starRingEnd ℂ) ((U (fun t => (x.1 t : ZMod p) * ((x.2 t).val : ZMod p)) :
          Matrix d d ℂ) i j)
    else 0 := by
  unfold Dilation.partner SubsetCapacity.pairChannel
  rw [TensorFlags.flagged_kraus]
  try rfl


end Nonadditivity.CatalogueBridge

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.DeterministicCatalogue Nonadditivity.Entropy
open scoped Classical Matrix

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
open Nonadditivity
open Nonadditivity.CatalogueBridge

private theorem cataloguePhysicalEstimatesProof (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : (period p ((p^2+1)/2))^2 ≤ 2*H) :
  let m := 2*H
  let J := (DeterministicCatalogue.ambient p H).val
  let h := Nat.sqrt p
  let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
  let θ := Real.logb 2 ((p : ℝ)/h)
  let d := Fin (p^(m/2))
  let V := Fin m → ZMod p
  let F := Fin m → (ZMod p)ˣ
  let B := fun v w : V =>
    ∑ i, ∑ j, v i * J i j * w j
  ∃ (W : V → Matrix d d ℂ) (v : V ≃ₗ[ZMod p] V),
    W 0 = 1 ∧
    (∀ x y, W x * W y = ZMod.stdAddChar (B x y/2) • W (x+y)) ∧
    (∀ x, W (-x) = (W x)ᴴ) ∧
    (∀ x, (W x).trace = if x=0 then (Fintype.card d : ℂ) else 0) ∧
    (∀ y w, B (v y) w = ∑ i, y i*w i) ∧
  ∃ U : V → unitary (Matrix d d ℂ), (∀ y, (U y : Matrix d d ℂ) = W (-(v y))) ∧
  ∃ P : KrausChannel d ((Fin m → Bool) × d) (Fin m → Bool × ZMod p),
  ∃ Q : KrausChannel d (F × d) (F × (Fin m → Fin h)),
    (∀ x b i j, P.kraus x (b,i) j =
      if (Prod.fst ∘ x) = b then
        (Real.sqrt (∏ t, (if (x t).1 then l else 1-l) / (p : ℝ)) : ℂ) *
          (U (fun t => if (x t).1 then 0 else (x t).2) : Matrix d d ℂ) i j
      else 0) ∧
    (∀ (x : F × (Fin m → Fin h)) a i j, Q.kraus x (a,i) j =
      if x.1 = a then
        (Real.sqrt ((Fintype.card (F × (Fin m → Fin h)) : ℝ)⁻¹) : ℂ) *
          (starRingEnd ℂ) ((U (fun t => (x.1 t : ZMod p) * ((x.2 t).val : ZMod p)) :
            Matrix d d ℂ) i j)
      else 0) ∧
    let T := FiniteQuantumChannel.ofKraus P
    let S := FiniteQuantumChannel.ofKraus Q
    let joint := P.tensor Q
    let C := FiniteQuantumChannel.ofKraus joint
    let rate := (m : ℝ) * l * θ
    let gap := (m : ℝ)/(2*(p : ℝ))
    let holevoGain := joint.holevoBits - P.holevoBits - Q.holevoBits
    let entropyDrop := (P.minimumEntropy + Q.minimumEntropy - joint.minimumEntropy) / Real.log 2
    let amp := fun (a : V) (i : d × d) =>
      (Real.sqrt (1/(Fintype.card d : ℝ)) : ℂ) * (U a : Matrix d d ℂ) i.1 i.2
    ∃ code : V → DensityMatrix (d × d),
      (∀ a i j, (code a).matrix i j = amp a i * star (amp a j)) ∧
      let law := fun (a : V) (o : ((Fin m → Bool) × F) × V) =>
        (∑ i : d × d, ∑ j : d × d, star (amp o.2 i) *
          (joint.output (code a)).matrix ((o.1.1,i.1),(o.1.2,i.2))
            ((o.1.1,j.1),(o.1.2,j.2)) * amp o.2 j).re
      let weight := (Fintype.card V : ℝ)⁻¹
      let measured := (shannon (fun o => ∑ a, weight * law a o) -
        ∑ a, weight * shannon (law a)) / Real.log 2
      Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × (F × d)) = (2*p*(p-1))^m ∧
      measured = rate ∧
      (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s + gap ≤ measured) ∧
      T.regularizedHolevo + S.regularizedHolevo + gap ≤ measured ∧
      measured ≤ joint.holevoBits ∧
      holevoGain = entropyDrop ∧
      gap ≤ C.regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo ∧
      gap ≤ holevoGain ∧ gap ≤ entropyDrop ∧
      let g := 1 / (2*(p : ℝ))
      let ε := Real.exp (-(m : ℝ)*g^2/(8*θ^2)) + (2 : ℝ)^(-(m : ℝ)*g/4)
      ∃ j : ℕ, ∃ support : ((Fin m → Bool) × F) → Finset V,
      ∃ mass : ((Fin m → Bool) × F) → V → ℝ,
        T.regularizedHolevo + S.regularizedHolevo + gap ≤
          Real.logb 2 (Fintype.card (Fin j → ZMod p) : ℝ) ∧
        (∀ f z, 0 ≤ mass f z) ∧ (∀ f z, z ∉ support f → mass f z = 0) ∧
        (∀ a f z, law a (f, a + z) = mass f z) ∧
        (∑ f, (∑ z, mass f z) * min 1
          ((((p ^ j - 1 : ℕ) : ℝ) * (support f).card) / (p : ℝ)^m)) ≤ ε := by
  intro m J h l θ d V F B
  let q := Classical.choice (QualitativeParameters.wide_bounds p big)
  let two := odd_characteristic big
  have ret : q.l = l := by rw [q.l_eq,q.root_eq]
  have lo : 0 ≤ q.l := by linarith only [q.retention_lo]
  have hi : q.l ≤ 1 := by linarith only [q.retention_hi]
  let A := J.toBilin'
  obtain ⟨ha,hn,X,⟨rp⟩,⟨rq⟩⟩ := cataloguePhysicalPair p H two q.l lo hi
  have bil (x y : V) : A x y = B x y := Matrix.toBilin'_apply J x y
  let U := DualMask.displacement A ha hn X
  have hh : 0 < h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  let P := Flagged.maskChannel q.l lo hi U
  let Q := Dilation.partner hh U
  refine ⟨X.W, DualMask.dual A hn, X.zero, ?_, X.adjoint, X.trace, ?_, U, fun _ => rfl,
    P, Q, ?_, ?_, ?_⟩
  · intro x y; rw [← bil]; exact X.mul x y
  · intro x y; rw [← bil]; exact DualMask.pairing A hn x y
  · intro x b i j; rw [←ret]; exact flat_mask_kraus U q.l lo hi x b i j
  · exact flat_dilation_kraus U hh
  intro T S joint C rate gap holevoGain entropyDrop amp
  let W := fun a : V => (U a : Matrix d d ℂ)
  let orth := Dilation.displacement_orthogonal A ha hn X
  let code := BellColumns.input W orth
  refine ⟨code,fun _ _ _ => rfl,?_⟩
  intro law weight measured
  have hm : Even m := ⟨H, by dsimp [m]; omega⟩
  have hd := Dilation.word_card p m hm
  have lawEq : ∀ a o, law a o = Dilation.readoutLaw (Nat.sqrt_le_self p) q.l a o :=
    Nonadditivity.CatalogueAudit.flat_channel_law A ha hn X two hd hh (Nat.sqrt_le_self p) q.l lo hi
  have measuredEq : measured = rate := by
    change Dilation.uniformInformationBits law = _
    rw [funext fun a => funext (lawEq a), Dilation.readoutLaw_information hh (Nat.sqrt_le_self p) q.l]
    dsimp only [rate,θ,Real.logb,h]
    rw [ret]
    ring
  let bell := (m:ℝ)*(q.l*QIT.log2 ((p:ℝ)/h))
  have bellEq : rate = bell := by dsimp only [rate,bell]; rw [ret,mul_assoc]; rfl
  have measuredBell := measuredEq.trans bellEq
  have rates := flatRates big size T S rp rq
  have sep : T.regularizedHolevo + S.regularizedHolevo + gap ≤ measured := by
    rw [measuredBell]
    have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have half : gap ≤ (m:ℝ)*(1/(p:ℝ)) := by
      change (m:ℝ)/(2*(p:ℝ)) ≤ _
      rw [one_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hp (by linarith)
    exact (add_le_add_right half _).trans rates.1
  have prod : measured ≤ joint.holevoBits := by
    rw [measuredEq]
    have bl := Dilation.representation_bell A ha hn two X hd hh q.l lo hi
    have scaled := div_le_div_of_nonneg_right bl (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    change (m:ℝ)*q.l*Real.log ((p:ℝ)/h) / Real.log 2 ≤ joint.holevoBits at scaled
    change (m:ℝ)*l*(Real.log ((p:ℝ)/h)/Real.log 2) ≤ _
    rw [←ret]; convert scaled using 1 <;> ring
  have eq : holevoGain = entropyDrop := flatEntropy A ha hn two X hd hh q.l lo hi
  have hP := T.chi_le_regularizedHolevo
  have hQ := S.chi_le_regularizedHolevo
  have hJ := C.chi_le_regularizedHolevo
  change P.holevoBits ≤ T.regularizedHolevo at hP
  change Q.holevoBits ≤ S.regularizedHolevo at hQ
  change joint.holevoBits ≤ C.regularizedHolevo at hJ
  have gain : gap ≤ holevoGain := by
    change gap ≤ joint.holevoBits-P.holevoBits-Q.holevoBits
    linarith only [hP,hQ,sep,prod]
  have dims := Dilation.register_dimensions p m hm
  refine ⟨dims.1,dims.2,measuredEq,?_,sep,prod,eq,?_,gain,gain.trans_eq eq,?_⟩
  · intro r s; rw [measuredBell]; exact rates.2 r s
  · linarith only [sep,prod,hJ]
  intro g ε
  have round := catalogue_rounding big ((wide_threshold_le_letter big).trans size)
  obtain ⟨j,support,mass,book,pos,supported,shift,err⟩ :=
    flatNoiseBudget (m:=m) q big (T.regularizedHolevo+S.regularizedHolevo) rates.1 round
  refine ⟨j,support,mass,book,pos,supported,?_,err⟩
  intro a f z
  exact (lawEq a (f,a+z)).trans (shift a f z)

end NativeEstimates

namespace Nonadditivity.CatalogueAudit
end Nonadditivity.CatalogueAudit

namespace Nonadditivity.CatalogueBridge
theorem count_eq (p h : ℕ) : CatalogueSubmission.count p h = DeterministicCatalogue.count p h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [CatalogueSubmission.count, DeterministicCatalogue.count, ih]

theorem period_eq (p h : ℕ) : CatalogueSubmission.period p h = DeterministicCatalogue.period p h := by
  rw [CatalogueSubmission.period,DeterministicCatalogue.period,count_eq]

theorem halfWidth_eq (p H : ℕ) : CatalogueSubmission.halfWidth p H = DeterministicCatalogue.halfWidth p H := by
  unfold CatalogueSubmission.halfWidth DeterministicCatalogue.halfWidth
  simp only [period_eq]

theorem copies_eq (p H : ℕ) : CatalogueSubmission.copies p H = DeterministicCatalogue.copies p H := by
  simp only [CatalogueSubmission.copies,DeterministicCatalogue.copies,halfWidth_eq,count_eq]

theorem paddingPairs_eq (p H : ℕ) : CatalogueSubmission.paddingPairs p H = DeterministicCatalogue.paddingPairs p H := by
  simp only [CatalogueSubmission.paddingPairs,DeterministicCatalogue.paddingPairs,halfWidth_eq,count_eq]


namespace S
open private unpack rowDigits from Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue


end S
namespace D


end D

variable (p : ℕ) [Fact p.Prime]




private theorem assemble_eq {m h c q f h' c' q' f' : ℕ}
    (hh : h=h') (hc : c=c') (hq : q=q') (hf : f=f') (hm : q*c*(2*h)+f*2=m)
    (hm' : q'*c'*(2*h')+f'*2=m)
    (left : Fin c → Matrix (Fin (2*h)) (Fin (2*h)) (ZMod p))
    (right : Fin c' → Matrix (Fin (2*h')) (Fin (2*h')) (ZMod p))
    (entries : ∀ i j, i.val=j.val → HEq (left i) (right j)) :
    Nonadditivity.CatalogueBridge.assemble p m h c q f hm left = Nonadditivity.CatalogueBridge.assemble p m h' c' q' f' hm' right := by
  subst h'; subst c'; subst q'; subst f'
  have ht : left = right := funext (fun i => eq_of_heq (entries i i rfl))
  rw [ht]

private theorem heq_matrixAt (h h' : ℕ) (hh : h = h') (i : Fin (CatalogueSubmission.count p h))
    (j : Fin (DeterministicCatalogue.count p h')) (hij : i.val=j.val) :
    HEq (CatalogueSubmission.matrixAt p h i) (DeterministicCatalogue.catalogue p h' j).val := by
  subst h'
  exact heq_of_eq (matrixAt_eq p h i j hij)

theorem ambient_eq (H : ℕ) : CatalogueSubmission.ambient p H =
    (DeterministicCatalogue.ambient p H).val := by
  let h := CatalogueSubmission.halfWidth p H
  let h' := DeterministicCatalogue.halfWidth p H
  change Nonadditivity.CatalogueBridge.assemble p (2*H) h (CatalogueSubmission.count p h) _ _ (CatalogueSubmission.size p H)
    (CatalogueSubmission.matrixAt p h) =
    Nonadditivity.CatalogueBridge.assemble p (2*H) h' (DeterministicCatalogue.count p h') _ _ (DeterministicCatalogue.size p H)
    (fun j => (DeterministicCatalogue.catalogue p h' j).val)
  have hh : h = h' := halfWidth_eq p H
  apply assemble_eq p hh ((count_eq p h).trans (congrArg _ hh))
    (copies_eq p H) (paddingPairs_eq p H)
  exact heq_matrixAt p h h' hh


end Nonadditivity.CatalogueBridge

open scoped Classical Matrix
open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy Finset

open Nonadditivity
open Nonadditivity.CatalogueSubmission

theorem solution (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : (period p ((p^2+1)/2))^2 ≤ 2*H) :
  let m := 2*H
  let J := ambient p H
  let h := Nat.sqrt p
  let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
  let θ := Real.logb 2 ((p : ℝ)/h)
  let d := Fin (p^(m/2))
  let V := Fin m → ZMod p
  let F := Fin m → (ZMod p)ˣ
  let B := fun v w : V =>
    ∑ i, ∑ j, v i * J i j * w j
  ∃ (W : V → Matrix d d ℂ) (v : V ≃ₗ[ZMod p] V),
    W 0 = 1 ∧
    (∀ x y, W x * W y = ZMod.stdAddChar (B x y/2) • W (x+y)) ∧
    (∀ x, W (-x) = (W x)ᴴ) ∧
    (∀ x, (W x).trace = if x=0 then (Fintype.card d : ℂ) else 0) ∧
    (∀ y w, B (v y) w = ∑ i, y i*w i) ∧
  ∃ U : V → unitary (Matrix d d ℂ), (∀ y, (U y : Matrix d d ℂ) = W (-(v y))) ∧
  ∃ P : KrausChannel d ((Fin m → Bool) × d) (Fin m → Bool × ZMod p),
  ∃ Q : KrausChannel d (F × d) (F × (Fin m → Fin h)),
    (∀ x b i j, P.kraus x (b,i) j =
      if (Prod.fst ∘ x) = b then
        (Real.sqrt (∏ t, (if (x t).1 then l else 1-l) / (p : ℝ)) : ℂ) *
          (U (fun t => if (x t).1 then 0 else (x t).2) : Matrix d d ℂ) i j
      else 0) ∧
    (∀ (x : F × (Fin m → Fin h)) a i j, Q.kraus x (a,i) j =
      if x.1 = a then
        (Real.sqrt ((Fintype.card (F × (Fin m → Fin h)) : ℝ)⁻¹) : ℂ) *
          (starRingEnd ℂ) ((U (fun t => (x.1 t : ZMod p) * ((x.2 t).val : ZMod p)) :
            Matrix d d ℂ) i j)
      else 0) ∧
    let T := FiniteQuantumChannel.ofKraus P
    let S := FiniteQuantumChannel.ofKraus Q
    let joint := P.tensor Q
    let C := FiniteQuantumChannel.ofKraus joint
    let rate := (m : ℝ) * l * θ
    let gap := (m : ℝ)/(2*(p : ℝ))
    let holevoGain := joint.holevoBits - P.holevoBits - Q.holevoBits
    let entropyDrop := (P.minimumEntropy + Q.minimumEntropy - joint.minimumEntropy) / Real.log 2
    let amp := fun (a : V) (i : d × d) =>
      (Real.sqrt (1/(Fintype.card d : ℝ)) : ℂ) * (U a : Matrix d d ℂ) i.1 i.2
    ∃ code : V → DensityMatrix (d × d),
      (∀ a i j, (code a).matrix i j = amp a i * star (amp a j)) ∧
      let law := fun (a : V) (o : ((Fin m → Bool) × F) × V) =>
        (∑ i : d × d, ∑ j : d × d, star (amp o.2 i) *
          (joint.output (code a)).matrix ((o.1.1,i.1),(o.1.2,i.2))
            ((o.1.1,j.1),(o.1.2,j.2)) * amp o.2 j).re
      let weight := (Fintype.card V : ℝ)⁻¹
      let measured := (shannon (fun o => ∑ a, weight * law a o) -
        ∑ a, weight * shannon (law a)) / Real.log 2
      Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × (F × d)) = (2*p*(p-1))^m ∧
      measured = rate ∧
      (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s + gap ≤ measured) ∧
      T.regularizedHolevo + S.regularizedHolevo + gap ≤ measured ∧
      measured ≤ joint.holevoBits ∧
      holevoGain = entropyDrop ∧
      gap ≤ C.regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo ∧
      gap ≤ holevoGain ∧ gap ≤ entropyDrop ∧
      let g := 1 / (2*(p : ℝ))
      let ε := Real.exp (-(m : ℝ)*g^2/(8*θ^2)) + (2 : ℝ)^(-(m : ℝ)*g/4)
      ∃ j : ℕ, ∃ support : ((Fin m → Bool) × F) → Finset V,
      ∃ mass : ((Fin m → Bool) × F) → V → ℝ,
        T.regularizedHolevo + S.regularizedHolevo + gap ≤
          Real.logb 2 (Fintype.card (Fin j → ZMod p) : ℝ) ∧
        (∀ f z, 0 ≤ mass f z) ∧ (∀ f z, z ∉ support f → mass f z = 0) ∧
        (∀ a f z, law a (f, a + z) = mass f z) ∧
        (∑ f, (∑ z, mass f z) * min 1
          ((((p ^ j - 1 : ℕ) : ℝ) * (support f).card) / (p : ℝ)^m)) ≤ ε := by
  rw [Nonadditivity.CatalogueBridge.ambient_eq]
  exact cataloguePhysicalEstimatesProof p H big
    ((Nonadditivity.CatalogueBridge.period_eq p ((p^2+1)/2)) ▸ size)
