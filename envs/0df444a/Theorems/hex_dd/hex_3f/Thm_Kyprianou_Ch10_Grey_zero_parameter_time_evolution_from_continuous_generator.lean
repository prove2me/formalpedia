-- Prove2me | Theorems.hex_dd.hex_3f.Thm_Kyprianou_Ch10_Grey_zero_parameter_time_evolution_from_continuous_generator
-- name    : Kyprianou.Ch10.Grey.zero_parameter_time_evolution_from_continuous_generator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:45:21.29666+00:00
-- url     : https://prove2.me/theorems/dd3f42c2-6e58-5597-a74a-7565c9f4eeee
-- title:
--   The actual time evolution extends from positive parameters to zero
-- statement:
--   Extend the integral equation by dominated convergence in the Laplace parameter. The resulting primitive proves time continuity and the differential equation at zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.zero_parameter_time_evolution_from_continuous_generator
    (U : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (hG : Continuous G)
    (hSpace : ∀ t, ContinuousWithinAt (U t) (Ici 0) 0)
    (hMono : ∀ t ≥ 0, MonotoneOn (U t) (Ici 0))
    (hNon : ∀ t ≥ 0, ∀ q ≥ 0, 0 ≤ U t q)
    (hTime : ∀ q > 0, Continuous (fun t => U t q))
    (hInit : HasDerivWithinAt (fun t => U t 0) (G (U 0 0)) (Ici 0) 0)
    (hPos : ∀ q > 0, ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (G (U t q)) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => U s 0) (G (U t 0)) (Ici 0) t := by sorry
