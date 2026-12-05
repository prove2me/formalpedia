-- Prove2me | solution 1 for Nonadditivity.Bell.flaggedRate
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:03:30.830404+00:00
-- url     : https://prove2.me/submissions/72c8bd1e-cc88-482e-b920-4d56c29e04e9

import Definitions.hex_b6.hex_03.Def_CapacityGap_Bell
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
namespace Nonadditivity.Bell

open Finset













private theorem retainedWeight {m : ℕ} (q : ℝ) (j : Fin m) :
    (∑ b : Fin m → Bool, (∏ i, Nonadditivity.Bell.bitWeight q (b i)) *
      (if b j then (1:ℝ) else 0)) = q := by
  classical
  let g (i : Fin m) (bit : Bool) : ℝ :=
    Nonadditivity.Bell.bitWeight q bit * (if i = j then (if bit then 1 else 0) else 1)
  have form (b : Fin m → Bool) : (∏ i, g i (b i)) =
      (∏ i, Nonadditivity.Bell.bitWeight q (b i)) * (if b j then (1:ℝ) else 0) := by
    unfold g
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← form]
  rw [← Fintype.prod_sum]
  have row (i : Fin m) : (∑ bit, g i bit) = if i = j then q else 1 := by
    rw [Fintype.sum_bool]
    by_cases hij : i = j <;> simp [g, Nonadditivity.Bell.bitWeight, hij]
  simp_rw [row]
  simp



end Nonadditivity.Bell

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
open Nonadditivity
open Nonadditivity.Bell

open Finset

theorem solution {m p h : ℕ} [NeZero p] (hh : 0 < h) (retention : ℝ)
    (H : Fin m → Finset (ZMod p)) (hc : ∀ i, (H i).card = h) :
    (∑ b : Fin m → Bool, (∏ i, if b i then retention else 1-retention) *
      (Real.log ((p:ℝ)^m) -
       Real.log ((Fintype.piFinset (fun i => if b i then H i else Finset.univ)).card : ℝ))) =
    (m:ℝ) * retention * Real.log ((p:ℝ)/h) := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  let rate := Real.log ((p:ℝ)/h)
  have point (b : Fin m → Bool) :
      Real.log ((p:ℝ)^m) -
        Real.log ((Fintype.piFinset (fun i => if b i then H i else Finset.univ)).card : ℝ) =
        ∑ i, (if b i then (1:ℝ) else 0) * rate := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => by cases b i <;> simp [hc, hp', hh'])]
    rw [Real.log_pow]
    have Hconst : (m : ℝ) * Real.log p = ∑ _i : Fin m, Real.log p := by simp
    rw [Hconst, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases b i <;> simp [hc, rate, Real.log_div hp' hh']
  simp_rw [point, Finset.mul_sum]
  rw [Finset.sum_comm]
  have fixed (i : Fin m) :
      (∑ b : Fin m → Bool, (∏ k, if b k then retention else 1-retention) *
        ((if b i then (1:ℝ) else 0) * rate)) = retention * rate := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact congrArg (· * rate) (retainedWeight retention i)
  simp_rw [fixed]
  simp [rate, mul_assoc]
