-- Prove2me | solution 1 for Nonadditivity.SMFiniteCompletion.retained_entropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:24.181305+00:00
-- url     : https://prove2.me/submissions/412df72c-a9ec-460a-aa56-e01d13e763d9

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_ab.hex_1c.Def_CapacityGap_NonadditiveMeanCore
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_0e.hex_89.Def_CapacityGap_TrialBounds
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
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
import Theorems.hex_45.hex_29.Thm_Nonadditivity_MaskLipschitz_nested

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool




theorem count_eq_card (b : Mask) : count b = (univ.filter (fun i => b i=true)).card := by
  simp [count,indicator]

theorem one (v : ℝ) (i : Fin m) : mean (indicator i) v = v := by
  simpa [mean,bit,indicator] using Tilt.supportSurvival v ({i}:Finset (Fin m))





theorem first (v : ℝ) : mean (count (m:=m)) v = m*v := by
  simp only [mean,count,Finset.mul_sum]
  rw [sum_comm]
  change (∑ i : Fin m, mean (indicator i) v) = _
  simp [one]





end Nonadditivity.MaskCounts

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




theorem bits_sites (b : Mask) : bits (sites b) = b := by funext i; simp [bits,sites]





variable (P : System p m d) (ρ : DensityMatrix d)











end Nonadditivity.PhysicalSprinkling

end

/-! Normalized entropy gain and memory for a completed mask and its independent restoration. -/
noncomputable section
namespace Nonadditivity.TrialBounds
open PhysicalSprinkling SprinkledMask MaskDerivative RegularMasks Finset
open scoped Classical
variable {N : ℕ}
local notation "Mask" => Fin N → Bool



theorem mean_scale (l a : ℝ) (f : Mask → ℝ) : mean (fun b => a*f b) l=a*mean f l := by
  simp only [mean, Finset.mul_sum, mul_left_comm]








end Nonadditivity.TrialBounds

end

/-! The finite-block entropy and divergence bounds charge the expected cost
of the original completed mask. Every estimate uses that same mask. -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask QueryAccounting
open scoped Classical
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

private theorem mean_sub (f g : Mask → ℝ) (l : ℝ) :
    mean (fun b => f b - g b) l = mean f l - mean g l := by
  simp only [mean, mul_sub, sum_sub_distrib]

/-- The completed mask has its original mean size plus the expected cost. -/
theorem mean_card (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (l : ℝ) :
    mean (fun b => ((C b).card : ℝ)) l = m*l + mean (added C) l := by
  have eq (b : Mask) : ((C b).card : ℝ) = count b + added C b := by
    rw [count_eq_card]
    change ((C b).card : ℝ) = ((sites b).card : ℝ) + (((C b).card-(sites b).card : ℕ) : ℝ)
    rw [Nat.cast_sub (card_le_card (inc b))]
    ring
  rw [show (fun b => ((C b).card : ℝ)) = (fun b => count b + added C b) from funext eq]
  simp only [mean, mul_add, sum_add_distrib]
  rw [← first l]
  rfl





theorem core_bound_mean (l θ L D δ : ℝ) (hl : l ∈ Set.Icc 0 1) (hL : 0 ≤ L)
    (C : Mask → Finset (Fin m)) (r : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (S f : Mask → ℝ)
    (balance : ∀ b, 2*S b ≤ ((C b).card : ℝ)*L - 2*f b)
    (contact : (m : ℝ)*(l*θ-D/2-δ) ≤ mean f l) :
    mean (fun b => 2*S b) l ≤ (m : ℝ)*(l*(L-2*θ)+D+2*δ)+r*L := by
  have avg := mean_mono hl fun b => (balance b).trans_eq
    (show (C b).card*L-2*f b = L*(C b).card-2*f b by ring)
  rw [mean_sub, TrialBounds.mean_scale, TrialBounds.mean_scale, mean_card C inc l] at avg
  simp only [TrialBounds.mean_scale] at avg ⊢
  nlinarith only [avg, contact, mul_le_mul_of_nonneg_left cost hL]



end Nonadditivity.NonadditiveMeanCore

end

/-! Finite entropy increments for a completed mask (SM Lemma S10). -/

open Nonadditivity
open Entropy PhysicalSprinkling NonadditiveMeanCore QueryAccounting SprinkledMask MaskDerivative
open scoped Classical Matrix

theorem solution {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l k u c ε : ℝ} (hN : 0 < N) (hl : l ∈ Set.Icc 0 1) (hk : 0 < k)
    (overhead : 0 ≤ ε) (cost : mean (added C) l ≤ N*c) :
    let f := deficit P ρ
    let δ := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2
      + ε - mean f l / (N*Real.log 2)
    TrialBounds.memory C f (Real.log p) l / Real.log 2 ≤
      l*Real.logb 2 (k^2/(p:ℝ)) + Real.logb 2 (1+((p:ℝ)-1)*u^2)
        + c*Real.logb 2 p + 2*δ := by
  intro f δ
  let L := Real.log (p:ℝ)
  let S := fun b => ((C b).card*L - 2*f (bits (C b)))/2
  have size : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have ln2 := Real.log_pos one_lt_two
  have sat : (N:ℝ)*(l*Real.log ((p:ℝ)/k) - Real.log (1+((p:ℝ)-1)*u^2)/2
      - δ*Real.log 2) ≤ mean f l := by
    dsimp only [δ, Real.logb]
    field_simp
    nlinarith only [mul_nonneg size.le (mul_nonneg overhead ln2.le)]
  have budget := core_bound_mean l (Real.log ((p:ℝ)/k)) L
    (Real.log (1+((p:ℝ)-1)*u^2)) (δ*Real.log 2) hl (Real.log_natCast_nonneg p)
    C (N*c) inc cost S f (fun b => by
      have mono := (MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ _ _ (inc b)).1
      change 0 ≤ (state P ρ (bits (sites b))).vonNeumann - (state P ρ (bits (C b))).vonNeumann at mono
      rw [bits_sites] at mono
      dsimp only [S, f, deficit]
      linarith only [mono]) sat
  simp_rw [show ∀ b, 2*S b = (C b).card*L-2*f (bits (C b)) by intro b; dsimp [S]; ring] at budget
  have scaled := div_le_div_of_nonneg_right budget size.le
  have logRatio : L-2*Real.log ((p:ℝ)/k) = Real.log (k^2/(p:ℝ)) := by
    rw [Real.log_div hp.ne' hk.ne', Real.log_div (pow_pos hk 2).ne' hp.ne', Real.log_pow]
    dsimp only [L]
    ring
  rw [logRatio] at scaled
  apply (div_le_iff₀ ln2).mpr
  change _ / (N:ℝ) ≤ _
  convert scaled using 1
  dsimp only [L, Real.logb]
  field_simp
  ring
