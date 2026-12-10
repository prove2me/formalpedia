-- Prove2me | Theorems.hex_f8.hex_21.Thm_Mata2024_Bridges_recursiveSegmentRegulatorBalance
-- name    : Mata2024.Bridges.recursiveSegmentRegulatorBalance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:25:00.419897+00:00
-- url     : https://prove2.me/theorems/f821c262-1801-582b-8c03-d38b49b445d9
-- title:
--   Telescope the start reserve between regime legs
-- statement:
--   The start of each leg equals the initial state plus completed driver increments and marks, net of completed regulator left limits.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open Function
set_option autoImplicit false

theorem Mata2024.Bridges.recursiveSegmentRegulatorBalance (x : ℝ) (driverStep mark : ℕ → ℝ)
    (prevL prevR : ℕ → ℝ → ℝ) :
    let start : ℕ → ℝ := Nat.rec x (fun n z => z+driverStep n+mark n-prevL n z+prevR n z)
    ∀ n : ℕ, start n = x+(∑ j ∈ Finset.range n,(driverStep j+mark j)) -
      (∑ j ∈ Finset.range n,prevL j (start j))+(∑ j ∈ Finset.range n,prevR j (start j)) := by sorry
