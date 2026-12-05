-- Prove2me | solution 1 for Nonadditivity.PhysicalSprinkling.cost
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:24.262086+00:00
-- url     : https://prove2.me/submissions/221820d8-11b9-4877-81a8-ff64aa692a67

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_45.hex_29.Thm_Nonadditivity_MaskLipschitz_nested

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

theorem sites_join (a b : Mask) : sites (joinMask a b) = sites a ∪ sites b := by ext i; simp [sites,joinMask]



variable (P : System p m d) (ρ : DensityMatrix d)











end Nonadditivity.PhysicalSprinkling

end

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/

open Nonadditivity
open Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p










variable (P : System p m d) (ρ : DensityMatrix d)

theorem solution (core : Mask → Finset (Fin m)) (hcore : ∀ b, sites b ⊆ core b)
    (r : ℕ) (hr : ∀ b, (core b).card-(sites b).card ≤ r) (b c : Mask) :
    let gap := deficit P ρ (joinMask (bits (core b)) c)-deficit P ρ (joinMask b c)
    0 ≤ gap ∧ gap ≤ (r:ℝ)*Real.log p := by
  let a := joinMask b c
  let z := joinMask (bits (core b)) c
  have incl : sites a ⊆ sites z := by
    simp only [a,z,sites_join,sites_bits]
    exact Finset.union_subset_union (hcore b) (Subset.rfl)
  have diff : sites z \ sites a ⊆ core b \ sites b := by
    simp only [a,z,sites_join,sites_bits]
    intro x hx
    simp only [mem_sdiff,mem_union,not_or] at hx ⊢
    exact ⟨hx.1.resolve_right hx.2.2,hx.2.1⟩
  have cnt := card_le_card diff
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset (hcore b)] at cnt
  have limit : (((sites z).card-(sites a).card:ℕ):ℝ) ≤ r := by exact_mod_cast cnt.trans (hr b)
  have bound := MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ _ _ incl
  let A := fun x => (state P ρ (bits x)).vonNeumann
  change 0 ≤ A (sites a)-A (sites z) ∧ A (sites a)-A (sites z) ≤ _ at bound
  dsimp only [A] at bound
  simp only [bits_sites] at bound
  have logpos := Real.log_natCast_nonneg p
  change 0 ≤ deficit P ρ z-deficit P ρ a ∧ deficit P ρ z-deficit P ρ a ≤ _
  unfold deficit
  constructor <;> linarith only [bound.1,bound.2,mul_le_mul_of_nonneg_right limit logpos]
