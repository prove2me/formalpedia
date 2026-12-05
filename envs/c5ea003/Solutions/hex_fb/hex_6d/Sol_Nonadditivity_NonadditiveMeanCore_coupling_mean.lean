-- Prove2me | solution 1 for Nonadditivity.NonadditiveMeanCore.coupling_mean
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:58.572474+00:00
-- url     : https://prove2.me/submissions/f7b91c8a-4e98-4fd9-bef8-e693f0fe8275

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_ab.hex_1c.Def_CapacityGap_NonadditiveMeanCore
import Definitions.hex_5e.hex_fe.Def_CapacityGap_QueryAccounting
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
import Theorems.hex_1e.hex_01.Thm_Nonadditivity_MaskDerivative_mean_union
import Theorems.hex_81.hex_68.Thm_Nonadditivity_PhysicalSprinkling_cost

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



private theorem point_cost (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (b c : Mask) :
    let e := deficit P ρ (joinMask (bits (C b)) c) - deficit P ρ (joinMask b c)
    0 ≤ e ∧ e ≤ added C b * Real.log p := by
  -- Specialize the one-mask entropy estimate to a rule supported only at b.
  let atMask (a : Mask) := if a = b then C b else sites a
  have sub (a : Mask) : sites a ⊆ atMask a := by
    by_cases h : a=b
    · subst a; simpa only [atMask, if_true] using inc b
    · simp [atMask, h]
  have bound (a : Mask) : (atMask a).card-(sites a).card ≤ (C b).card-(sites b).card := by
    by_cases h : a=b
    · subst a; simp [atMask]
    · simp [atMask, h]
  simpa only [atMask, if_true, added, Collision.trueSites, sites] using
    PhysicalSprinkling.cost P ρ atMask sub _ bound b c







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

theorem solution (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b)
    (l s : ℝ) (hl : l ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    let f := deficit P ρ
    let gap := sprinkled f (fun b => bits (C b)) l s - mean f (l+(1-l)*s)
    0 ≤ gap ∧ gap ≤ mean (added C) l * Real.log p := by
  intro f gap
  let diff (b c : Mask) := f (joinMask (bits (C b)) c) - f (joinMask b c)
  have eq : gap = mean (fun b => mean (diff b) s) l := by
    dsimp only [gap, sprinkled, diff]
    rw [← mean_union]
    simp only [mean_sub]
    rfl
  have inner (b : Mask) : 0 ≤ mean (diff b) s ∧ mean (diff b) s ≤ Real.log p * added C b := by
    constructor
    · rw [← TrialBounds.mean_const (N := m) s 0]
      exact mean_mono hs fun c => (point_cost P ρ C inc b c).1
    · rw [← TrialBounds.mean_const (N := m) s (Real.log p * added C b)]
      exact mean_mono hs fun c => ((point_cost P ρ C inc b c).2).trans_eq (mul_comm _ _)
  rw [eq, mul_comm (mean _ _), ← TrialBounds.mean_scale]
  constructor
  · rw [← TrialBounds.mean_const (N := m) l 0]
    exact mean_mono hl fun b => (inner b).1
  · exact mean_mono hl fun b => (inner b).2
