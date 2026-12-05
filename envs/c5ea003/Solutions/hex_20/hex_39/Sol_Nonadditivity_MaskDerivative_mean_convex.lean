-- Prove2me | solution 1 for Nonadditivity.MaskDerivative.mean_convex
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:10.993535+00:00
-- url     : https://prove2.me/submissions/8c486339-b799-4e06-b5c9-50966d061994

import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]









private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, Nonadditivity.MaskDerivative.omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : Nonadditivity.MaskDerivative.omitWeight p i (form x a) = Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change Nonadditivity.MaskDerivative.omitWeight p i (form true a) * _ * _ + Nonadditivity.MaskDerivative.omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)







end
end Nonadditivity.MaskDerivative

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
open Nonadditivity
open Nonadditivity.MaskDerivative
open Finset


variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution (f : (I → Bool) → ℝ)
    (h : ∀ i j b, i ≠ j → 0 ≤ increment (increment f i) j b) :
    ConvexOn ℝ (Set.Icc 0 1) (mean f) := by
  let d (p : ℝ) := ∑ i, mean (increment f i) p
  let dd (p : ℝ) := ∑ i, ∑ j, mean (increment (increment f i) j) p
  have d1 (p : ℝ) : HasDerivAt (mean f) (d p) p := mean_hasDerivAt f p
  have d2 (p : ℝ) : HasDerivAt d (dd p) p :=
    HasDerivAt.fun_sum (fun i _ => mean_hasDerivAt (increment f i) p)
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := d) (f'' := dd) (convex_Icc 0 1)
    (fun p _ => (d1 p).continuousAt.continuousWithinAt)
    (fun p _ => (d1 p).hasDerivWithinAt) (fun p _ => (d2 p).hasDerivWithinAt) ?_
  intro p hp
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := interior_subset hp
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun b _ =>
    mul_nonneg (Finset.prod_nonneg (fun k _ => by cases b k <;>
      simp [bit, hp'.1, sub_nonneg.mpr hp'.2])) (by
        by_cases hij : i = j
        · subst j; simp [increment, Function.update_idem]
        · exact h i j b hij))))
