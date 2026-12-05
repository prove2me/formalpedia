-- Prove2me | solution 1 for Nonadditivity.SMFiniteContact.wide_secants
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:11.377979+00:00
-- url     : https://prove2.me/submissions/113381bb-4615-4407-a097-e0ea168aedf0

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Theorems.hex_9c.hex_3e.Thm_Nonadditivity_SMFiniteContact_wide_bernoulli_quadratic

/-! Finite entropy secants for the narrower density interval of the revised manuscript. -/

open Nonadditivity
open Nonadditivity.SMFiniteContact
open Contact MaskDerivative PhysicalSprinkling

theorem solution (h : ℝ → ℝ) {l rate ceiling η θ : ℝ}
    (hl : l ∈ Set.Icc (1/2) 0.5001) (hη : 0 < η) (hη' : η ≤ 0.05)
    (hθ : 0 < θ) (hr : l+2*θ ≤ 0.55)
    (cv : ConvexOn ℝ (Set.Icc 0 1) h) (hd : DifferentiableAt ℝ h l)
    (contact : ∀ v ∈ Set.Icc (0.45:ℝ) 0.55,
      h v ≤ ceiling+(v-l)*rate+binaryKL v l/Real.log 2) :
    let δ := ceiling-h l
    rate-2.92*η-δ/η ≤ deriv h l ∧
      h (l+2*θ)-h (l+θ) ≤ θ*rate+11.68*θ^2+δ+θ*(2.92*η+δ/η) := by
  intro δ
  obtain ⟨lo, hi⟩ := hl
  have ll : l ∈ Set.Icc (0.45:ℝ) 0.55 := ⟨by linarith, by linarith⟩
  have mid : l ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have quadratic (v : ℝ) (hv : v ∈ Set.Icc (0.45:ℝ) 0.55) :
      h v ≤ ceiling+(v-l)*rate+2.92*(v-l)^2 :=
    (contact v hv).trans (add_le_add_right (wide_bernoulli_quadratic hv ll) _)
  have left := quadratic (l-η) ⟨by linarith, by linarith⟩
  have leftSlope := cv.slope_le_deriv (x := l-η) ⟨by linarith, by linarith⟩ mid (by linarith) hd
  rw [slope_def_field, show l-(l-η)=η by ring, div_le_iff₀ hη] at leftSlope
  have lower : rate-2.92*η-δ/η ≤ deriv h l := by
    apply (mul_le_mul_iff_of_pos_right hη).mp
    dsimp [δ]
    field_simp
    nlinarith only [left,leftSlope]
  have tangent := cv.deriv_le_slope mid (y := l+θ) ⟨by linarith,by linarith⟩ (by linarith) hd
  rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hθ] at tangent
  have right := quadratic (l+2*θ) ⟨by linarith,hr⟩
  dsimp only [δ] at lower ⊢
  refine ⟨lower,?_⟩
  nlinarith only [right,tangent,mul_le_mul_of_nonneg_left lower hθ.le]
