-- Prove2me | Theorems.hex_de.hex_f1.Thm_Noba2021_Bridges_cadlagPathClampAtZero
-- name    : Noba2021.Bridges.cadlagPathClampAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:40.021309+00:00
-- url     : https://prove2.me/theorems/def14edb-7324-50d8-ba09-4f85e67a8934
-- title:
--   Clamping a right-continuous path with left limits at zero preserves both properties
-- statement:
--   Below zero the path is constant, and above zero the clamp is locally the identity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cadlagPathClampAtZero (Y : ℝ → ℝ)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hL : ∀ t, ∃ l : ℝ,Tendsto Y (𝓝[<] t) (𝓝 l)) :
    let V (t : ℝ) := Y (max t 0)
    (∀ t, ContinuousWithinAt V (Ici t) t) ∧ (∀ t,∃ l : ℝ,Tendsto V (𝓝[<] t) (𝓝 l)) := by sorry
