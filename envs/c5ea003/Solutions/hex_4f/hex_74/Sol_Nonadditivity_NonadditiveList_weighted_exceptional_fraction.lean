-- Prove2me | solution 1 for Nonadditivity.NonadditiveList.weighted_exceptional_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:25.694057+00:00
-- url     : https://prove2.me/submissions/09c3338a-0084-439f-ba5b-5d5b5ace797b

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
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
import Theorems.hex_4d.hex_0b.Thm_Nonadditivity_NonadditiveList_weighted_color_fraction

/-! Every conditional law and every Schur core are quantified inside the
event for a single sampled alternating form. -/

open Nonadditivity
open Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical

theorem solution (p m : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    ((weightedExceptional p m).card:ℝ) / Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
      Real.exp (-10*(m:ℝ)) := by
  let P (a : Fin m → Fin 4) := 0.47*(m:ℝ) ≤ (positions a 2).card ∧
      ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m
  let goodSizes := univ.filter P
  let bad (a : Fin m → Fin 4) := univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)
  let total : ℝ := Fintype.card (UpperPairs (Fin m) → ZMod p)
  have cover : weightedExceptional p m ⊆ goodSizes.biUnion bad := by
    intro J hJ
    by_contra outside
    apply (mem_filter.mp hJ).2
    intro a hq hb _
    by_contra fail
    exact outside (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _, hq, hb⟩,
      mem_filter.mpr ⟨mem_univ _,fail⟩⟩)
  calc
    _ ≤ ((∑ a ∈ goodSizes, (bad a).card : ℕ):ℝ)/total := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ a ∈ goodSizes, ((bad a).card:ℝ)/total := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _a ∈ goodSizes, Real.exp (-(p:ℝ)*m/8) := by
      apply sum_le_sum
      intro a h
      obtain ⟨rows,cols⟩ := (mem_filter.mp h).2
      exact weighted_color_fraction a big rows cols
    _ ≤ (4:ℝ)^m*Real.exp (-(p:ℝ)*m/8) := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast goodSizes.card_le_univ.trans (by simp : Fintype.card (Fin m → Fin 4) ≤ 4^m)
    _ ≤ _ := by
      have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have p100 : 100 ≤ (p:ℝ) := by linarith only [big,Real.log_le_sub_one_of_pos hp]
      rw [←Real.exp_log (by norm_num : (0:ℝ)<4),←Real.exp_nat_mul,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have budget : Real.log 4 - (p:ℝ)/8 ≤ -10 := by
        rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        linarith only [p100,Real.log_two_lt_d9]
      linarith only [mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α:=ℝ) m)]
