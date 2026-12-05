-- Prove2me | solution 1 for Nonadditivity.NonadditiveList.heavy_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:40.514646+00:00
-- url     : https://prove2.me/submissions/85c83cf4-f383-4df4-a48d-020215d4ef82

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
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]







omit [Fact p.Prime] in
theorem roundedWeight_nonneg (s : RoundedRow p) (y : ZMod p) : 0 ≤ roundedWeight s y := by
  unfold roundedWeight
  positivity

theorem roundedWeight_sum (s : RoundedRow p) : ∑ y, roundedWeight s y ≤ 1 := by
  have all : ∑ z : Option (ZMod p), s.val.count z = p := by
    rw [Multiset.sum_count_eq_card (by simp), s.property]
  rw [Fintype.sum_option] at all
  have bound : ∑ y : ZMod p, s.val.count (some y) ≤ p := by omega
  have realBound : ∑ y : ZMod p, (s.val.count (some y):ℝ) ≤ (p:ℝ) := by exact_mod_cast bound
  simp only [roundedWeight, ← sum_div, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ (by exact mul_pos (by norm_num) (Nat.cast_pos.mpr (Fact.out : p.Prime).pos))).2
  linarith











end Nonadditivity.NonadditiveList

end

/-! A finite net for all row distributions. The spare symbol records unused
integer mass, so a rounded row is a multiset of size p on p+1 symbols. -/

open Nonadditivity
open Nonadditivity.NonadditiveList
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem solution {q : ℕ} (s : Fin q → RoundedRow p) :
    ((heavyAnswers s).card:ℝ)/Fintype.card (Fin q → ZMod p) ≤
      (((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹ := by
  let a := (p:ℝ)^(-0.93:ℝ)
  let w (y : Fin q → ZMod p) := ∏ i, roundedWeight (s i) (y i)
  have all : ∑ y, w y ≤ 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum]
    calc
      _ ≤ ∏ _ : Fin q, (1:ℝ) := Finset.prod_le_prod
        (fun i _ => sum_nonneg fun y _ => roundedWeight_nonneg (s i) y)
        (fun i _ => roundedWeight_sum (s i))
      _ = _ := by simp
  have mass : ((heavyAnswers s).card:ℝ)*a^q ≤ 1 := calc
    _ = ∑ _ ∈ heavyAnswers s, a^q := by simp
    _ ≤ ∑ y ∈ heavyAnswers s, w y := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ y, w y := sum_le_univ_sum_of_nonneg (fun y => prod_nonneg (fun i _ => roundedWeight_nonneg (s i) (y i)))
    _ ≤ _ := all
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  change _ / (p:ℝ)^q ≤ ((a*p)^q)⁻¹
  rw [mul_pow,mul_inv_rev,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by rw [←one_div]; exact (le_div_iff₀ (pow_pos ha q)).2 mass) (pow_nonneg hp.le _)
