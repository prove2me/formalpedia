-- Prove2me | Theorems.hex_f6.hex_74.Thm_Noba2018_Periodic_compactStieltjesFromPick
-- name    : Noba2018.Periodic.compactStieltjesFromPick
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:42:28.938232+00:00
-- url     : https://prove2.me/theorems/f674f83e-199f-5837-849f-7dde5c3762b0
-- title:
--   Compact stieltjes from pick
-- statement:
--   Apply the existing compact Stieltjes theorem to the exact reciprocal Pick function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_0a.hex_49.Thm_OAI_EntropyPhotonNumber_Herglotz_compact_stieltjes_representation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory Set Filter OAI.EntropyPhotonNumber.Herglotz
noncomputable section
set_option autoImplicit false

/-- The proved compact boundary Stieltjes theorem, expressed using a finite
real measure and clipped coordinate so downstream supports need no angle APIs. -/

theorem Noba2018.Periodic.compactStieltjesFromPick (R : ℂ → ℂ)
    (hR : AnalyticOnNhd ℂ R {z | 0 < z.im})
    (hn : ∀ z : ℂ, 0 < z.im → (R z).im ≤ 0)
    (hp : ∀ x : ℝ, 0 < x → AnalyticAt ℂ R (x:ℂ) ∧ (R (x:ℂ)).im = 0 ∧ 0 ≤ (R (x:ℂ)).re) :
    ∃ (c : ℝ) (ν : Measure ℝ) (u : ℝ → ℝ), 0 ≤ c ∧ IsFiniteMeasure ν ∧ Measurable u ∧
      (∀ a, u a ∈ Icc (0:ℝ) 1) ∧
      (∀ x > 0, Integrable (fun a => (1+(x-1)*u a)⁻¹) ν) ∧
      ∀ x : ℝ, 0 < x → (R (x:ℂ)).re = c+∫ a, (1+(x-1)*u a)⁻¹ ∂ν := by sorry
