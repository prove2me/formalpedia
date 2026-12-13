-- Prove2me | Theorems.hex_e3.hex_47.Thm_RefractedLevy2010_Bridges_monotoneSmoothFeedbackApproximation
-- name    : RefractedLevy2010.Bridges.monotoneSmoothFeedbackApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:21:58.610544+00:00
-- url     : https://prove2.me/theorems/e347c7aa-1464-58ad-8d0c-d45a48080858
-- title:
--   Convergence from smooth monotone to bounded monotone feedback
-- statement:
--   Treat the integral of the difference of the feedback rates along the limiting solution as a driver error. Dominated convergence and pathwise stability force convergence at the fixed terminal time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.monotoneSmoothFeedbackApproximation (F U : ℝ → ℝ) (hU : Measurable U)
    (δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (q : ℝ → ℝ) (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∀ z, q z ≤ 1)
    (r : ℕ → ℝ → ℝ) (hr : ∀ n, Measurable (r n)) (hrMono : ∀ n, Monotone (r n))
    (hr0 : ∀ n z, 0 ≤ r n z) (hr1 : ∀ n z, r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (q z)))
    (V : ℕ → ℝ → ℝ) (hV : ∀ n, Measurable (V n))
    (heq : ∀ s ∈ Icc 0 T, U s = F s - δ * ∫ t in (0 : ℝ)..s, q (U t))
    (hveq : ∀ n, ∀ s ∈ Icc 0 T, V n s = F s - δ * ∫ t in (0 : ℝ)..s, r n (V n t)) :
    Tendsto (fun n => V n T) atTop (𝓝 (U T))  := by sorry
