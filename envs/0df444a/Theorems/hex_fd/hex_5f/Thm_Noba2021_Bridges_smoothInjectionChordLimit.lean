-- Prove2me | Theorems.hex_fd.hex_5f.Thm_Noba2021_Bridges_smoothInjectionChordLimit
-- name    : Noba2021.Bridges.smoothInjectionChordLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:32:58.624487+00:00
-- url     : https://prove2.me/theorems/fd5f789c-89ff-57fa-8355-baf5703ab506
-- title:
--   Lower regulator chords converge to the smooth derivative or jump secant
-- statement:
--   For a continuous injection point, squeeze the mean value intermediate point; for an injection jump, use continuity of the chord.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.smoothInjectionChordLimit (w d : ℝ → ℝ) (hd : Continuous d)
    (hWD : ∀ x, HasDerivAt w (d x) x)
    (y r : ℕ → ℝ) (hr : ∀ n, 0<r n)
    (hY : Tendsto y atTop (𝓝 0)) (j : ℝ) (hj : 0≤j) (hR : Tendsto r atTop (𝓝 j)) :
    Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop
      (𝓝 (if j=0 then d 0 else (w 0-w (-j))/j)) := by sorry
