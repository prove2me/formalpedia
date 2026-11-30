-- Prove2me | Theorems.hex_f8.hex_c0.Thm_MarkovScattering_Spacetime_cycleBoost_add
-- name    : MarkovScattering.Spacetime.cycleBoost_add
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:05:33.81781+00:00
-- url     : https://prove2.me/theorems/f8c0d5eb-d2dd-5bb5-a670-a5f8b5ed960d
-- title:
--   Successive biased-cycle boosts add their parameters
-- statement:
--   For any real parameters s,t and real energy–momentum pair z, applying the specified boost of s and then the boost of t gives the boost with parameter s+t.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L217-L220

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleBoost_add (s t : ℝ) (z : ℝ × ℝ) :
    cycleBoost (s + t) z = cycleBoost t (cycleBoost s z) := by sorry
