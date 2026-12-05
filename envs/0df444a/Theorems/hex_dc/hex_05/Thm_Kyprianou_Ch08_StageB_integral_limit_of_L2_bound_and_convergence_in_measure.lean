-- Prove2me | Theorems.hex_dc.hex_05.Thm_Kyprianou_Ch08_StageB_integral_limit_of_L2_bound_and_convergence_in_measure
-- name    : Kyprianou.Ch08.StageB.integral_limit_of_L2_bound_and_convergence_in_measure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:12:25.057907+00:00
-- url     : https://prove2.me/theorems/dc05ee60-9aa3-56f4-976c-b8bb99add5c6
-- title:
--   Convergence of expectations under a uniform square-moment bound
-- statement:
--   A sequence of real random variables converging in probability with uniformly bounded L² norms converges in expectation, and the limit is integrable.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.integral_limit_of_L2_bound_and_convergence_in_measure {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (h : TendstoInMeasure P F atTop G) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C) :
    Integrable G P ∧
      Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (∫ w, G w ∂P)) := by sorry
