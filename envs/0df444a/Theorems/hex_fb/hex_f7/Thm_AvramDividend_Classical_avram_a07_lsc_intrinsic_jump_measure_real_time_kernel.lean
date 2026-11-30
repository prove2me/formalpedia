-- Prove2me | Theorems.hex_fb.hex_f7.Thm_AvramDividend_Classical_avram_a07_lsc_intrinsic_jump_measure_real_time_kernel
-- name    : AvramDividend.Classical.avram_a07_lsc_intrinsic_jump_measure_real_time_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:14:23.133161+00:00
-- url     : https://prove2.me/theorems/fbf7c0d1-26a8-5da0-93d6-3f68627c106b
-- title:
--   Real-time same-space intrinsic jump kernel for the LevyStochCalc bridge
-- statement:
--   Push the intrinsic same-sample-space s-finite jump kernel forward from nonnegative times to real times. Measurable rectangle evaluation exactly agrees with the original Avram jump counts, giving the first interface to the real-time LevyStochCalc Poisson random measure.
-- source:
--   Avram intrinsic jump kernel and measurable pushforward to LevyStochCalc real time.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Kernel.Composition.MapComap
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_intrinsic_jump_measure_real_time_kernel
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ κ : Kernel Ω (ℝ × ℝ), IsSFiniteKernel κ ∧
      (∀ ω, κ ω =
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))).map
          (fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)))) ∧
      (∀ (s t : ℝ≥0) (B : Set ℝ), MeasurableSet B → ∀ ω,
        κ ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B) =
          ((Measure.count.restrict {u : ℝ≥0 |
            0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
            (fun u : ℝ≥0 => (u, X.X u ω -
              Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc s t ×ˢ B)) := by sorry
