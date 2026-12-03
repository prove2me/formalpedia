-- Prove2me | solution 1 for Talagrand.mass_mul_mass_le_exp
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:28.207512+00:00
-- url     : https://prove2.me/submissions/a5dc6d5f-eee4-45ad-906d-81f0c2b6cac0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ce.hex_11.Thm_Talagrand_Eexp_mul_mass_le_one
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Talagrand
open scoped BigOperators

theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {p : Fin n → α → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (A S : Finset (Fin n → α))
    {t : ℝ} (hS : ∀ x ∈ S, t ≤ dTsq A x) :
    mass p A * mass p S ≤ Real.exp (-(t / 4)) := by
  have hwt (x : Fin n → α) : 0 ≤ wt p x := by
    exact Finset.prod_nonneg (fun i _ => hp0 i (x i))
  have hmass : 0 ≤ mass p A := by
    exact Finset.sum_nonneg (fun x _ => hwt x)
  have htail : mass p S * Real.exp (t / 4) ≤ Eexp p A := by
    unfold mass Eexp
    rw [Finset.sum_mul]
    calc
      ∑ x ∈ S, wt p x * Real.exp (t / 4) ≤
          ∑ x ∈ S, wt p x * Real.exp (dTsq A x / 4) := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hS x hx) (by norm_num)))
          (hwt x)
      _ ≤ ∑ x : Fin n → α, wt p x * Real.exp (dTsq A x / 4) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro x _ _
        exact mul_nonneg (hwt x) (Real.exp_pos _).le
  have hbound : (mass p A * mass p S) * Real.exp (t / 4) ≤ 1 := by
    calc
      _ = (mass p S * Real.exp (t / 4)) * mass p A := by ring
      _ ≤ Eexp p A * mass p A := mul_le_mul_of_nonneg_right htail hmass
      _ ≤ 1 := Talagrand.Eexp_mul_mass_le_one p hp0 hp1 A
  have hdiv := (le_div_iff₀ (Real.exp_pos (t / 4))).2 hbound
  simpa only [one_div, Real.exp_neg] using hdiv

