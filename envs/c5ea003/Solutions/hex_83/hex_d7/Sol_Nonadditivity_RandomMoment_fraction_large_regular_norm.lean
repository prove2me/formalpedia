-- Prove2me | solution 1 for Nonadditivity.RandomMoment.fraction_large_regular_norm
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:04.686362+00:00
-- url     : https://prove2.me/submissions/e0e4144a-6db0-4459-9a22-ec889a06e9df

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_37.hex_69.Def_Nonadditivity_HaarMomentTail
import Theorems.hex_a9.hex_af.Thm_Nonadditivity_RandomMoment_mean_regular_trace_bound

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/

noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}










variable [NeZero p]

















section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]









end Representation















private theorem shift_star (J : Nonadditivity.RandomMoment.Form p m) (v : Nonadditivity.RandomMoment.V p m) :
    (shift J v).conjTranspose = shift J (-v) := by
  ext a b
  change star (if b = v + a then _ else _) = _
  simp only [shift, Matrix.of_apply]
  by_cases h : b = v + a
  · subst b
    have hneg : alternating J (-v) (v + a) = -alternating J v a := by
      unfold alternating
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Pi.neg_apply, Pi.add_apply]
      ring
    simp only [ite_true, neg_add_cancel_left, hneg]
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  · have h' : ¬ a = -v + b := by
      intro ha
      apply h
      rw [ha, add_neg_cancel_left]
    simp [h, h']

/-- The radial operator is Hermitian at every real value of its parameter. -/
theorem radialOperator_hermitian (J : Nonadditivity.RandomMoment.Form p m) (z : ℝ) : (radialOperator J z).IsHermitian := by
  unfold Matrix.IsHermitian radialOperator
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_pow, Complex.star_def,
    Complex.conj_ofReal, shift_star]
  have hwt (v : Nonadditivity.RandomMoment.V p m) : Nonadditivity.RandomMoment.wt (-v) = Nonadditivity.RandomMoment.wt v := by simp [Nonadditivity.RandomMoment.wt]
  change (∑ v : Nonadditivity.RandomMoment.V p m, (z : ℂ)^Nonadditivity.RandomMoment.wt v • shift J (-v)) = ∑ v, (z : ℂ)^Nonadditivity.RandomMoment.wt v • shift J v
  have he := Equiv.sum_comp (Equiv.neg (Nonadditivity.RandomMoment.V p m)) (fun v => (z : ℂ)^Nonadditivity.RandomMoment.wt v • shift J v)
  simpa only [Equiv.neg_apply, hwt] using he

open scoped Matrix.Norms.L2Operator





section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]









end Physical

end Nonadditivity.RandomMoment

end

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/


open Nonadditivity
open Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}










variable [NeZero p]

















section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]









end Representation



















open scoped Matrix.Norms.L2Operator

theorem solution {p : ℕ} [Fact p.Prime] (m b : ℕ) (z T : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hT : 0 < T) :
    (((Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p m => T ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Nonadditivity.RandomMoment.Form p m)) ≤
      (p : ℝ)^m * ((p : ℝ)^((2*b)*(2*b)) * (1 + ((p : ℝ)-1)*z^2)^(b*m)) / T^(2*b) := by
  classical
  let q := 2*b
  let D := (Fintype.card (Nonadditivity.RandomMoment.V p m) : ℝ)
  let F := (Fintype.card (Nonadditivity.RandomMoment.Form p m) : ℝ)
  let bad := Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p m => T ≤ ‖radialOperator J z‖)
  have hF : 0 < F := by dsimp [F]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : D = (p : ℝ)^m := by simp [D, Nonadditivity.RandomMoment.V, ZMod.card]
  have hMarkov : (bad.card : ℝ) * T^q ≤ ∑ J : Nonadditivity.RandomMoment.Form p m, ((radialOperator J z)^q).trace.re := by
    calc
      _ = ∑ J ∈ bad, T^q := by simp
      _ ≤ ∑ J ∈ bad, ‖radialOperator J z‖^q := Finset.sum_le_sum
        (fun J hj => pow_le_pow_left₀ hT.le (Finset.mem_filter.mp hj).2 q)
      _ ≤ ∑ J : Nonadditivity.RandomMoment.Form p m, ‖radialOperator J z‖^q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum (fun J _ =>
        HaarMomentTail.norm_pow_le_trace_even _ (radialOperator_hermitian J z) b)
  have hMean := mean_regular_trace_bound (p := p) m b z hz0 hz1
  simp only [Complex.div_natCast_re, Complex.re_sum, ← Finset.sum_div] at hMean
  change (∑ J : Nonadditivity.RandomMoment.Form p m, ((radialOperator J z)^q).trace.re) / D / F ≤ _ at hMean
  change (bad.card : ℝ) / F ≤ _
  apply (le_div_iff₀ (pow_pos hT q)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hF]
  have hbound := (div_le_iff₀ hD).mp ((div_le_iff₀ hF).mp hMean)
  rw [hd] at hbound
  linarith [hMarkov]
