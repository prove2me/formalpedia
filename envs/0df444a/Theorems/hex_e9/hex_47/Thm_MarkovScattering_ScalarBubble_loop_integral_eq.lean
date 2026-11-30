-- Prove2me | Theorems.hex_e9.hex_47.Thm_MarkovScattering_ScalarBubble_loop_integral_eq
-- name    : MarkovScattering.ScalarBubble.loop_integral_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:24:20.496642+00:00
-- url     : https://prove2.me/theorems/e9478427-1e87-5408-9f35-1fece0b00afb
-- title:
--   Exact scalar Euclidean bubble at zero external energy
-- statement:
--   For any positive fixed line energies a and b, integrating the product Lₐ(k)Lᵦ(k) over one real loop-energy variable with measure dk/(2π) gives 2/(a+b). This includes coincident energies a=b.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ScalarBubble.lean#L77-L86

import Definitions.hex_d3.hex_ed.Def_MarkovScattering_ScalarBubbleIntegral

set_option autoImplicit false
open MeasureTheory Filter Topology MarkovScattering.ScalarBubble
noncomputable section

theorem MarkovScattering.ScalarBubble.loop_integral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : loopIntegral a b = 2/(a+b) := by sorry
