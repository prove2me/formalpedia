-- Prove2me | solution 1 for Nonadditivity.NonadditiveMeanCore.mass_lower_mean
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:47.670076+00:00
-- url     : https://prove2.me/submissions/65fd1662-6566-4f2a-8da1-e5df66e81366

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_ab.hex_1c.Def_CapacityGap_NonadditiveMeanCore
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
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Theorems.hex_14.hex_e9.Thm_Nonadditivity_QueryAccounting_thinning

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









end Nonadditivity.NonadditiveMeanCore

end

/-! The finite-block entropy and divergence bounds charge the expected cost
of the original completed mask. Every estimate uses that same mask. -/

open Nonadditivity
open Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask QueryAccounting
open scoped Classical
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

theorem solution (C : Mask → Finset (Fin m)) (r l t : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (ht : t ≤ 1) :
    (1-t)*((m : ℝ)*(1-l)-r) ≤ average C l t (fun _ _ _ => 1) := by
  rw [thinning C l t (fun _ _ => 1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  have eq (b : Mask) : (∑ i, if i∈C b then 0 else (1:ℝ)) = (m:ℝ)-(C b).card := by
    have c := Finset.card_add_card_compl (C b)
    simp only [Fintype.card_fin] at c
    calc
      _ = ∑ i, if i∈(C b)ᶜ then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈C b <;> simp [hi]
      _ = ((C b)ᶜ.card : ℝ) := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
      _ = _ := by exact sub_eq_of_eq_add (by exact_mod_cast c.symm.trans (Nat.add_comm _ _)) |>.symm
  simp_rw [eq]
  rw [mean_sub, TrialBounds.mean_const, mean_card C inc l]
  linarith
