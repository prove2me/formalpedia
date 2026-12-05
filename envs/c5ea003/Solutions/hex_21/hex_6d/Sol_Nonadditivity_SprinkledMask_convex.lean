-- Prove2me | solution 1 for Nonadditivity.SprinkledMask.convex
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:22.156937+00:00
-- url     : https://prove2.me/submissions/faa37af3-6df7-46bc-97ac-9f9f9f4518f1

import Definitions.hex_12.hex_9e.Def_CapacityGap_SprinkledMask
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Theorems.hex_20.hex_39.Thm_Nonadditivity_MaskDerivative_mean_convex

/-! Two independent mask draws with a core completed after the first draw.
Both the near-contact gain and the enlarged singleton cost retain uniform
finite bounds in the number of original tensor coordinates. -/
noncomputable section
namespace Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool



theorem join_update (b c : Mask) (i : Fin m) (v : Bool) :
    joinMask b (Function.update c i v) = Function.update (joinMask b c) i (b i || v) := by
  funext j
  by_cases h : j=i
  · subst j; simp [joinMask]
  · simp [joinMask,h,Function.update_of_ne]

theorem anchor_increment (f : Mask → ℝ) (b c : Mask) (i : Fin m) :
    increment (fun z => f (joinMask b z)) i c =
      if b i then 0 else increment f i (joinMask b c) := by
  unfold increment
  simp only [join_update]
  cases h : b i <;> simp

theorem anchor_convex (f : Mask → ℝ) (h : ∀ i j c, i ≠ j → 0 ≤ increment (increment f i) j c)
    (b : Mask) : ConvexOn ℝ (Set.Icc 0 1) (mean (fun c => f (joinMask b c))) := by
  apply mean_convex
  intro i j c hij
  change 0 ≤ increment (fun z => increment (fun a => f (joinMask b a)) i z) j c
  simp_rw [anchor_increment]
  cases b i <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rw [anchor_increment]
    cases hj : b j <;> simp [h i j _ hij]
  · simp [increment]



private theorem mass_nonneg {v : ℝ} (hv : v∈Set.Icc 0 1) (b : Mask) :
    0 ≤ ∏ i, bit v (b i) := prod_nonneg fun i _ => by cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2]







end Nonadditivity.SprinkledMask

end

/-! Two independent mask draws with a core completed after the first draw.
Both the near-contact gain and the enlarged singleton cost retain uniform
finite bounds in the number of original tensor coordinates. -/

open Nonadditivity
open Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem solution (f : Mask → ℝ) (core : Mask → Mask) (l : ℝ) (hl : l∈Set.Icc 0 1)
    (h : ∀ i j c, i≠j → 0 ≤ increment (increment f i) j c) :
    ConvexOn ℝ (Set.Icc 0 1) (sprinkled f core l) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  let F (c : Mask) (s : ℝ) := mean (fun z => f (joinMask (core c) z)) s
  let w (c : Mask) := ∏ i, bit l (c i)
  change (∑ c, w c*F c (a*x+b*y)) ≤ a*(∑ c, w c*F c x)+b*(∑ c, w c*F c y)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have point : F c (a*x+b*y) ≤ a*F c x+b*F c y := (anchor_convex f h (core c)).2 hx hy ha hb hab
  calc
    _ ≤ w c*(a*F c x+b*F c y) := mul_le_mul_of_nonneg_left point (mass_nonneg hl c)
    _ = _ := by ring
