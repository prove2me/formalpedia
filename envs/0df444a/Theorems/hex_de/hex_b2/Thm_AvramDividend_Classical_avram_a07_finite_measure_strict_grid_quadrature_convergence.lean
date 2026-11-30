-- Prove2me | Theorems.hex_de.hex_b2.Thm_AvramDividend_Classical_avram_a07_finite_measure_strict_grid_quadrature_convergence
-- name    : AvramDividend.Classical.avram_a07_finite_measure_strict_grid_quadrature_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:18:06.99048+00:00
-- url     : https://prove2.me/theorems/deb212d6-67a8-581d-9f30-f513d6d83b26
-- title:
--   Finite-measure quadrature convergence for strict stopped intervals
-- statement:
--   Bounded cell coefficients converging at each strict interior point along the unique containing right-closed cell yield convergence of the quadrature integral over the strict stopped interval.
-- source:
--   A07 stopped Gaussian drift and dividend mesh consistency

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology

theorem AvramDividend.Classical.avram_a07_finite_measure_strict_grid_quadrature_convergence (μ : Measure ℝ) (ρ : ℝ)
    (hFinite : μ (Ioo 0 ρ) < ⊤)
    (g : ℕ → ℕ → ℝ)
    (hg : ∀ m, Monotone (g m))
    (hstart : ∀ m, g m 0 = 0)
    (hend : ∀ m, g m (m+1) = ρ)
    (c : ℕ → ℕ → ℝ) (f : ℝ → ℝ)
    (B : ℝ) (hBound : ∀ᶠ m in atTop,
      ∀ i ∈ Finset.range (m+1), |c m i| ≤ B)
    (hLocal : ∀ t ∈ Ioo 0 ρ, ∀ i : ℕ → ℕ,
      (∀ m, i m ∈ Finset.range (m+1) ∧
        t ∈ Ioc (g m (i m)) (g m (i m+1))) →
      Tendsto (fun m => c m (i m)) atTop (𝓝 (f t))) :
    Tendsto (fun m => ∑ i ∈ Finset.range (m+1),
      c m i * (μ (Ioc (g m i) (g m (i+1)) ∩ Ioo 0 ρ)).toReal)
      atTop (𝓝 (∫ t in Ioo 0 ρ, f t ∂μ))  := by sorry
