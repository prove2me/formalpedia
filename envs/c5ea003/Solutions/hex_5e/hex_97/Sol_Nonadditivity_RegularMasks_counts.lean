-- Prove2me | solution 1 for Nonadditivity.RegularMasks.counts
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:50.12553+00:00
-- url     : https://prove2.me/submissions/a4a00258-2224-43fb-93cd-a3ca3a7d440d

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e9.hex_67.Def_CapacityGap_RegularMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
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
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

open Nonadditivity
open Nonadditivity.RegularMasks
open MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem solution (b c : Mask) (C : Finset (Fin m)) (sub : sites b ⊆ C) :
    count (query b c)-((C.card-(sites b).card:ℕ):ℝ) ≤ count (query (bits C) c) ∧
      count (added (bits C) c) ≤ count (added b c) := by
  have incl : sites (query (bits C) c) ⊆ sites (query b c) := by
    intro i hi
    simp [query,sites,RegularMasks.flip,joinMask,bits] at hi ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hi.1 (sub (by simp [sites,hb]))),hi.2⟩
  have lost : sites (query b c) \ sites (query (bits C) c) ⊆ C \ sites b := by
    intro i hi
    simp [query,sites,RegularMasks.flip,joinMask,bits] at hi ⊢
    grind
  have inc : sites (added (bits C) c) ⊆ sites (added b c) := by
    intro i hi
    simp [added,sites,RegularMasks.flip,joinMask,bits] at hi ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hi.1 (sub (by simp [sites,hb]))),hi.2⟩
  have h := card_le_card lost
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset sub] at h
  simp only [count_eq_card]
  change ((sites (query b c)).card:ℝ)-_ ≤ (sites (query (bits C) c)).card ∧
    ((sites (added (bits C) c)).card:ℝ) ≤ (sites (added b c)).card
  constructor
  · have h' : (sites (query b c)).card ≤ (sites (query (bits C) c)).card+(C.card-(sites b).card) := by omega
    have real : ((sites (query b c)).card:ℝ) ≤ (sites (query (bits C) c)).card+((C.card-(sites b).card:ℕ):ℝ) := by exact_mod_cast h'
    linarith only [real]
  · exact_mod_cast card_le_card inc
