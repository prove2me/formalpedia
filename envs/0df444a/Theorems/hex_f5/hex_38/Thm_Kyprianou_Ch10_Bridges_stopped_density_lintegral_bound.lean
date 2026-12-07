-- Prove2me | Theorems.hex_f5.hex_38.Thm_Kyprianou_Ch10_Bridges_stopped_density_lintegral_bound
-- name    : Kyprianou.Ch10.Bridges.stopped_density_lintegral_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:31:43.227647+00:00
-- url     : https://prove2.me/theorems/f53856e5-63c0-5db8-b6b2-069dff6694cc
-- title:
--   The stopped density inherits an upper bound on approximating integrals
-- statement:
--   Pass to the right limit in the nonnegative densities by Fatou on the restricted event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.stopped_density_lintegral_bound    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω}
    (D : Ω → ℝ≥0∞) (d : ℕ → Ω → ℝ≥0∞) (hd : ∀ n, Measurable (d n))
    (hlim : ∀ᵐ w ∂P.restrict A, Tendsto (fun n => d n w) atTop (nhds (D w)))
    (b : ℝ≥0∞) (hb : ∀ n, (∫⁻ w in A, d n w ∂P) ≤ b) :
    (∫⁻ w in A, D w ∂P) ≤ b := by sorry
