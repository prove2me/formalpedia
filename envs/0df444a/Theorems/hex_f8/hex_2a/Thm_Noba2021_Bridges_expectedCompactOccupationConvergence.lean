-- Prove2me | Theorems.hex_f8.hex_2a.Thm_Noba2021_Bridges_expectedCompactOccupationConvergence
-- name    : Noba2021.Bridges.expectedCompactOccupationConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:41.338915+00:00
-- url     : https://prove2.me/theorems/f82a9c23-d2fb-5e93-8a4c-574968cea798
-- title:
--   Dominated convergence of bounded expected occupation integrals
-- statement:
--   Convert almost-everywhere pathwise convergence of bounded occupation integrands into convergence of the expected integral.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.expectedCompactOccupationConvergence {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : ℝ) (hC : 0≤C)
    (G : ℕ → Ω → ℝ → ℝ) (g : Ω → ℝ → ℝ)
    (hm : ∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (G n ω) (volume.restrict (Ioc 0 T)))
    (hb : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖G n ω s‖≤C)
    (hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun n => G n ω s) atTop (𝓝 (g ω s)))
    (hP : ∀ n, AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) T,G n ω s ∂(volume : Measure ℝ)) P) :
    Tendsto (fun n => ∫ ω, ∫ s in Ioc (0:ℝ) T,G n ω s ∂(volume : Measure ℝ) ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) T,g ω s ∂(volume : Measure ℝ) ∂P)) := by sorry
