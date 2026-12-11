-- Prove2me | Theorems.hex_fa.hex_a3.Thm_Mata2024_Bridges_boundedProductKillConvergence
-- name    : Mata2024.Bridges.boundedProductKillConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:47:09.851175+00:00
-- url     : https://prove2.me/theorems/faa3035d-0eb8-5c89-9ca3-dc278e5adc5a
-- title:
--   BoundedProductKillConvergence
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.boundedProductKillConvergence {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (Y : (Ω×ℝ)→ℝ) (Yn : ℕ→(Ω×ℝ)→ℝ)
    (T : Ω→ℝ≥0∞) (Tn : ℕ→Ω→ℝ≥0∞)
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)) ∧ ∀ n, Tn n ω ≤ T ω)
    (hTY : ∀ n, Measurable (Tn n)) (hMY : ∀ n, Measurable (Yn n))
    (f : ℝ→ℝ) (hf : Measurable f) (hF : ∀ y, ‖f y‖ ≤ C)
    (hL : ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))),
      Tendsto (fun n => f (Yn n z)) atTop (𝓝 (f (Y z)))) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (A : Ω→ℝ≥0∞) (B : Ω×ℝ→ℝ) (z : Ω×ℝ) :=
      if (z.2.toNNReal : ℝ≥0∞) < A z.1 then Real.exp (-α*z.2)*f (B z) else 0
    Tendsto (fun n => ∫ z, K (Tn n) (Yn n) z ∂μ) atTop (𝓝 (∫ z, K T Y z ∂μ)) := by sorry
