-- Prove2me | solution 1 for Nonadditivity.NonadditiveMeanRadicalProbability.finite_bound
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:50.321765+00:00
-- url     : https://prove2.me/submissions/1cce73d8-0dbb-48a1-b40c-65b818dd2fd8

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_47.hex_2d.Def_CapacityGap_NonadditiveMeanRadicalProbability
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
import Theorems.hex_74.hex_90.Thm_Nonadditivity_CommonForm_ambient_nullity_le
import Theorems.hex_d8.hex_ed.Thm_Nonadditivity_PrincipalMinor_simultaneous_nullity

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

/-! The one-use mean-radical predicate of admissibility holds with probability
tending to one, along all dimensions and uniformly in the Bernoulli density. -/

noncomputable section
namespace Nonadditivity.NonadditiveMeanRadicalProbability
open Finset Filter RandomForm
open scoped Classical Topology









theorem mem_good {p m : ℕ} [Fact p.Prime] {J : Forms p m} {l : ℝ} :
    J ∈ good p m l ↔ meanRadical J l ≤ Real.sqrt m := by simp [good]









end Nonadditivity.NonadditiveMeanRadicalProbability

end

/-! The one-use mean-radical predicate of admissibility holds with probability
tending to one, along all dimensions and uniformly in the Bernoulli density. -/


open Nonadditivity
open Nonadditivity.NonadditiveMeanRadicalProbability
open Finset Filter RandomForm
open scoped Classical Topology

set_option maxHeartbeats 1200000 in

theorem solution (p m : ℕ) [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    {l : ℝ} (hl : l ∈ Set.Icc 0 1) :
    exceptionalFraction p m l ≤ (8:ℝ)^m/(p:ℝ)^((m.sqrt/2)^2) := by
  classical
  obtain ⟨G,hG,size⟩ := PrincipalMinor.simultaneous_nullity (ι:=Fin m) (m.sqrt/2) h₂
  have natroot : (m.sqrt:ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.le_sqrt'.mp (le_refl m.sqrt)
  have size' : 2*(m.sqrt/2) ≤ m.sqrt := by omega
  have good_of (J : Forms p m) (hJ : J ∈ G) : J ∈ good p m l := by
    apply mem_good.mpr
    unfold meanRadical
    rw [←TrialBounds.mean_const (N := m) l (Real.sqrt m)]
    apply NonadditiveMeanCore.mean_mono hl
    intro b
    have h := (CommonForm.ambient_nullity_le J (Collision.trueSites b)).trans
      ((size J hJ (Collision.trueSites b)).le.trans size')
    exact (Nat.cast_le.mpr h : (_ : ℝ) ≤ _).trans natroot
  have sub : (good p m l)ᶜ ⊆ Gᶜ := fun _ h => Finset.mem_compl.mpr (fun a => (Finset.mem_compl.mp h) (good_of _ a))
  have frac := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub) : (((good p m l)ᶜ.card:ℝ)) ≤ _)
    (Nat.cast_nonneg (Fintype.card (Forms p m)) : (0:ℝ) ≤ _)
  apply frac.trans
  simp only [Fintype.card_fin,ZMod.card] at hG
  simpa only [card_compl,pow_two] using hG
