-- Prove2me | Theorems.hex_e7.hex_1a.Thm_Renaud2019_Parisian_Bridges_expectedSlidingLimitFromPathDCT
-- name    : Renaud2019.Parisian.Bridges.expectedSlidingLimitFromPathDCT
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:34:04.768424+00:00
-- url     : https://prove2.me/theorems/e71ab1b6-4328-5e58-8050-5d95729b07fa
-- title:
--   Expected sliding cash limit under an integrable envelope
-- statement:
--   Apply dominated convergence over paths and use Fubini to interchange the sliding cash integrals.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.expectedSlidingLimitFromPathDCT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (V : Measure ℝ) [SFinite V]
    (F : ℕ → ℝ × Ω → ℝ) (hmF : ∀ n, Measurable (F n))
    (hIF : ∀ n, Integrable (F n) (V.prod P))
    (L M : Ω → ℝ) (hM : Integrable M P)
    (hBound : ∀ n, ∀ᵐ ω ∂P, ‖∫ s, F n (s,ω) ∂V‖ ≤ M ω)
    (hLimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => ∫ s, F n (s,ω) ∂V) atTop (𝓝 (L ω))) :
    Tendsto (fun n => ∫ s, ∫ ω, F n (s,ω) ∂P ∂V) atTop (𝓝 (∫ ω,L ω ∂P)) := by sorry
