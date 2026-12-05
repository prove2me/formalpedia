-- Prove2me | solution 1 for Nonadditivity.SMUniformRows.weighted_fiber_entropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:59.512591+00:00
-- url     : https://prove2.me/submissions/490435f5-6667-4dfa-9cea-75cbd70e8021

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_93.hex_a3.Def_CapacityGap_CurrentWeightedForm
import Definitions.hex_cb.hex_e1.Def_CapacityGap_SMUniformRowsQuantum
import Mathlib.Algebra.BigOperators.Field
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
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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

/-! Exact chain rule and error bookkeeping at each node of a cq word
ensemble, including answers of probability zero. -/
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]





variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

















omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']







end Nonadditivity.PosteriorEntropy

end

/-! The product-likelihood recovery estimate applied to the true posterior row laws. -/

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

theorem solution (big : 336 ≤ Real.log p) (hp : 0 < p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B) (u : Finset X) :
    (0.93*Real.log p-Real.log 2) * q * ((u.card:ℝ)-B) ≤
      (u.card:ℝ) * ∑ i, shannon (prob (fun _ => 1) u (f i)) := by
  classical
  let C := 0.93*Real.log p-Real.log 2
  have cpos : 0 ≤ C := by dsimp [C]; linarith only [big,Real.log_two_lt_d9]
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp only [card_empty,Nat.cast_zero,zero_sub,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg cpos (Nat.cast_nonneg q)) (neg_nonpos.mpr (Nat.cast_nonneg B))
  let w := fun _ : X => (1:ℝ)
  let ν (i : Fin q) := prob w u (f i)
  have mass (s : Finset X) : TreeBudget.mass w s = s.card := by simp [w,TreeBudget.mass]
  have pos : 0 < TreeBudget.mass w u := by rw [mass]; exact_mod_cast hu.card_pos
  have νpos (i : Fin q) (y : Y) : 0 ≤ ν i y := prob_pos w (fun _ => zero_le_one) u (f i) y
  have total (i : Fin q) : ∑ y,ν i y = 1 := prob_sum w u (f i) pos
  have atword (x : X) (hx : x∈u) (i : Fin q) : 0 < ν i (f i x) := by
    apply div_pos _ pos
    rw [mass]
    exact_mod_cast card_pos.mpr (show (cell u (f i) (f i x)).Nonempty from ⟨x,by simp [cell,hx]⟩)
  let surprise (x : X) (i : Fin q) := -Real.log (ν i (f i x))
  have nonneg (x : X) (i : Fin q) : 0 ≤ surprise x i := by
    apply neg_nonneg.mpr (Real.log_nonpos (νpos _ _) _)
    rw [← total i]; exact single_le_sum (fun y _ => νpos i y) (mem_univ _)
  let likelihood (x : X) := ∏ i,ν i (f i x)
  let threshold := (2*(p:ℝ)^(-0.93:ℝ))^q
  let good := u.filter (fun x => ¬threshold ≤ likelihood x)
  have survivors : (u.card:ℝ) - B ≤ good.card := by
    have bad := (Finset.card_le_card (show u.filter (fun x => threshold ≤ likelihood x) ⊆
        univ.filter (fun x => threshold ≤ likelihood x) from fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)).trans (recovers ν νpos total)
    have both := card_filter_add_card_filter_not (s:=u) (p:=fun x => threshold ≤ likelihood x)
    change _ + good.card = u.card at both
    exact_mod_cast (show (u.card:ℤ) - B ≤ good.card by omega)
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have outside (x : X) (hx : x∈good) : C*q ≤ ∑ i,surprise x i := by
    obtain ⟨inx,small⟩ := mem_filter.mp hx
    have posProd := Finset.prod_pos (s:=univ) (fun i _ => atword x inx i)
    have logs := (Real.log_lt_log posProd (lt_of_not_ge small)).le
    change Real.log (∏ i,ν i (f i x)) ≤ Real.log ((2*(p:ℝ)^(-0.93:ℝ))^q) at logs
    rw [Real.log_prod (fun i _ => (atword x inx i).ne'),Real.log_pow,
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos pp _).ne',Real.log_rpow pp] at logs
    simp only [surprise,Finset.sum_neg_distrib,C]
    linarith only [logs]
  have row (i : Fin q) : (u.card:ℝ)*shannon (ν i) = ∑ x ∈ u,surprise x i := by
    rw [← cell_sum u (f i) (fun x => surprise x i)]
    simp only [shannon,mul_neg,mul_sum,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    have remass := weighted_probability w u (f i) pos y
    rw [mass,mass] at remass
    change (u.card:ℝ)*ν i y = _ at remass
    calc
      _ = ((cell u (f i) y).card:ℝ)*(-Real.log (ν i y)) := by rw [← remass]; ring
      _ = _ := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl (fun x hx => by change _ = -Real.log (ν i (f i x)); rw [(mem_filter.mp hx).2])
  have all := Finset.sum_le_sum (s:=good) (fun x hx => outside x hx)
  simp only [sum_const,nsmul_eq_mul] at all
  have extend := Finset.sum_le_sum_of_subset_of_nonneg (s:=good) (t:=u) (f:=fun x => ∑ i, surprise x i) (filter_subset _ _)
    (fun x _ _ => Finset.sum_nonneg (fun i _ => nonneg x i))
  change C*q*((u.card:ℝ)-B) ≤ (u.card:ℝ)*∑ i, shannon (ν i)
  rw [Finset.mul_sum]; simp_rw [row]
  rw [Finset.sum_comm]
  linarith only [all,extend,mul_le_mul_of_nonneg_left survivors (mul_nonneg cpos (Nat.cast_nonneg q))]
