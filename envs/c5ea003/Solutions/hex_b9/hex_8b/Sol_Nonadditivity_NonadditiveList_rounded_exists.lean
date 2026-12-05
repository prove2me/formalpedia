-- Prove2me | solution 1 for Nonadditivity.NonadditiveList.rounded_exists
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:54.84108+00:00
-- url     : https://prove2.me/submissions/b737ec4b-dd3e-4b69-968b-773e9a009cca

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_b2.hex_d8.Def_CapacityGap_CurrentWeightedNet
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

/-! A finite net for all row distributions. The spare symbol records unused
integer mass, so a rounded row is a multiset of size p on p+1 symbols. -/

open Nonadditivity
open Nonadditivity.NonadditiveList
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem solution (ν : ZMod p → ℝ) (lo : ∀ y, 0 ≤ ν y) (mass : ∑ y, ν y = 1) :
    ∃ s : RoundedRow p, ∀ y, ν y ≤ 2*roundedWeight s y := by
  classical
  let n (y : ZMod p) := ⌊(p:ℝ)*ν y⌋₊
  let T : Multiset (Option (ZMod p)) := ∑ y, Multiset.replicate (n y) (some y)
  have cardT : T.card = ∑ y, n y := by simp [T,Multiset.card_sum]
  have total : T.card ≤ p := by
    have realBound := Finset.sum_le_sum (s:=univ) fun (y : ZMod p) _ =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg p) (lo y))
    rw [← mul_sum, mass, mul_one] at realBound
    rw [cardT]
    exact_mod_cast realBound
  let R : RoundedRow p := ⟨T + Multiset.replicate (p-T.card) none, by
    simp only [Multiset.card_add,Multiset.card_replicate]; omega⟩
  have counts (y : ZMod p) : R.val.count (some y) = n y := by
    simp [R,T,Multiset.count_sum',Multiset.count_replicate]
  refine ⟨R,fun y => ?_⟩
  unfold roundedWeight
  rw [counts]
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hi : (p:ℝ)*ν y < (n y : ℝ)+1 := Nat.lt_floor_add_one _
  field_simp
  linarith
