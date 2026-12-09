-- Prove2me | Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
-- name    : Noba2021.Bridges.uniformTimeGridEndpointLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:35:11.315906+00:00
-- url     : https://prove2.me/theorems/e347c148-c55e-5272-b027-bdfdf5f905c2
-- title:
--   Grid-cell endpoint limits from the two correct sides
-- statement:
--   The left endpoint approaches from strictly below the sampled time, and the right endpoint approaches from at or above it.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformTimeGridEndpointLimits (T s : ℝ) (hT : 0<T) (hs : s∈Ioc (0:ℝ) T) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
    Tendsto (fun n => (k n:ℝ)*δ n) atTop (𝓝[<] s) ∧
      Tendsto (fun n => ((k n:ℝ)+1)*δ n) atTop (𝓝[Ici s] s) := by sorry
