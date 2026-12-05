-- Prove2me | solution 1 for Nonadditivity.MaskDerivative.mean_union
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:10.887565+00:00
-- url     : https://prove2.me/submissions/8b7d7666-ca2c-45fb-9a41-11d80041127c

import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
open Nonadditivity
open Nonadditivity.MaskDerivative
open Finset


variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution (f : (I → Bool) → ℝ) (p q : ℝ) :
    mean (fun b => mean (fun c => f (fun i => b i || c i)) q) p =
      mean f (p+(1-p)*q) := by
  classical
  let g (i : I) (x : Bool × Bool) (y : Bool) := if (x.1 || x.2) = y then
    bit p x.1 * bit q x.2 else 0
  have row (i : I) (y : Bool) : (∑ x : Bool × Bool, g i x y) = bit (p+(1-p)*q) y := by
    cases y <;> simp [g, bit, Fintype.sum_prod_type] <;> ring
  have prod (b c y : I → Bool) :
      (∏ i, g i (b i, c i) (y i)) =
        if (fun i => b i || c i) = y then (∏ i, bit p (b i)) * ∏ i, bit q (c i) else 0 := by
    simp only [g, Fintype.prod_ite_zero, Finset.prod_mul_distrib, funext_iff]
  unfold mean
  have weight (y : I → Bool) : (∏ i, bit (p+(1-p)*q) (y i)) =
      ∑ x : I → Bool × Bool, ∏ i, g i (x i) (y i) := by
    calc
      _ = ∏ i, ∑ x, g i x (y i) := Finset.prod_congr rfl (fun i _ => (row i _).symm)
      _ = _ := Fintype.prod_sum _
  simp_rw [weight, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (I → Bool))) (t := (Finset.univ : Finset (I → Bool × Bool)))]
  let E := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)
  rw [← E.symm.sum_comp (fun x => ∑ y, (∏ i, g i (x i) (y i)) * f y), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change _ = ∑ y, (∏ i, g i (b i, c i) (y i)) * f y
  simp_rw [prod, ite_mul, zero_mul]
  simp [mul_assoc]
