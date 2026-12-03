-- Prove2me | solution 2 for Talagrand.mass_mul_mass_le_exp
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:26.667334+00:00
-- url     : https://prove2.me/submissions/ebe38fff-5246-477c-8c16-a6a796dbc1c8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ce.hex_11.Thm_Talagrand_Eexp_mul_mass_le_one
import Definitions.hex_7c.hex_48.Def_Probability_TalagrandProduct
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Talagrand
set_option autoImplicit false

private theorem mass_from_moment {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {p : Fin n → α → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (A S : Finset (Fin n → α)) {t : ℝ}
    (hS : ∀ x ∈ S, t ≤ dTsq A x)
    (hmoment : Eexp p A * mass p A ≤ 1) :
    mass p A * mass p S ≤ Real.exp (-(t / 4)) := by
  have hwt (x : Fin n → α) : 0 ≤ wt p x :=
    Finset.prod_nonneg (fun i _ => hp0 i (x i))
  have hmass : 0 ≤ mass p A :=
    Finset.sum_nonneg (fun x _ => hwt x)
  have hmoment_lower : mass p S * Real.exp (t / 4) ≤ Eexp p A := by
    calc
      mass p S * Real.exp (t / 4) =
          ∑ x ∈ S, wt p x * Real.exp (t / 4) := by
        simp only [mass, Finset.sum_mul]
      _ ≤ ∑ x ∈ S, wt p x * Real.exp (dTsq A x / 4) := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hS x hx) (by positivity)))
          (hwt x)
      _ ≤ ∑ x : Fin n → α, wt p x * Real.exp (dTsq A x / 4) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro x _ _
        exact mul_nonneg (hwt x) (le_of_lt (Real.exp_pos _))
      _ = Eexp p A := rfl
  have hexp : Real.exp (-(t / 4)) * Real.exp (t / 4) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (t / 4))).mp
  rw [hexp]
  calc
    (mass p A * mass p S) * Real.exp (t / 4) =
        mass p A * (mass p S * Real.exp (t / 4)) := mul_assoc _ _ _
    _ ≤ mass p A * Eexp p A := mul_le_mul_of_nonneg_left hmoment_lower hmass
    _ ≤ 1 := by simpa only [mul_comm] using hmoment


theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {p : Fin n → α → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (A S : Finset (Fin n → α))
    {t : ℝ} (hS : ∀ x ∈ S, t ≤ dTsq A x) :
    mass p A * mass p S ≤ Real.exp (-(t / 4)) := by
  exact mass_from_moment hp0 A S hS (Talagrand.Eexp_mul_mass_le_one p hp0 hp1 A)
