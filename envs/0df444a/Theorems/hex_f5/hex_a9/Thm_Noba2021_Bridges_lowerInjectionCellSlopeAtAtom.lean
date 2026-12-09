-- Prove2me | Theorems.hex_f5.hex_a9.Thm_Noba2021_Bridges_lowerInjectionCellSlopeAtAtom
-- name    : Noba2021.Bridges.lowerInjectionCellSlopeAtAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:39:53.944029+00:00
-- url     : https://prove2.me/theorems/f5a9b879-02b9-5830-bff3-a9dab3f8b3ac
-- title:
--   Injection chord converges to the capital cost at an actual lower atom
-- statement:
--   The post-control endpoint converges to zero and the nonzero injection chord converges to a segment entirely in the lower affine region.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.lowerInjectionCellSlopeAtAtom (w : ℝ → ℝ) (β j : ℝ) (hj : 0<j)
    (hw : ContinuousAt w 0) (hLower : ∀ z≤0, w z=w 0+β*z)
    (y r : ℕ → ℝ) (hY : Tendsto y atTop (𝓝 0)) (hR : Tendsto r atTop (𝓝 j)) :
    Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop (𝓝 β) := by sorry
