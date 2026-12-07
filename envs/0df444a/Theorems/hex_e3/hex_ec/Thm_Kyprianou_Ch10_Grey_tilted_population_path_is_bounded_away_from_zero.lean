-- Prove2me | Theorems.hex_e3.hex_ec.Thm_Kyprianou_Ch10_Grey_tilted_population_path_is_bounded_away_from_zero
-- name    : Kyprianou.Ch10.Grey.tilted_population_path_is_bounded_away_from_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:48:39.81231+00:00
-- url     : https://prove2.me/theorems/e3ec0842-9b65-5c36-b10f-eb1eb213d74b
-- title:
--   Under the finite-horizon tilt countable earlier observations stay bounded away from zero
-- statement:
--   Use the original first-small-state observation bound as its threshold decreases. A macroscopic endpoint after arbitrarily small earlier states has zero original probability, while the tilt vanishes at a zero endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Grey.tilted_population_path_is_bounded_away_from_zero {Ω : Type} [MeasurableSpace Ω] {ι : Type} [LinearOrder ι] [Countable ι]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hY : HasIdentifiedMechanism Y T)
    (ρ : ℝ) (x t : Time) (s : ι → Time) (hs : Monotone s) (hst : ∀ i, s i ≤ t) :
    ((Y.law x).withDensity (populationDensity Y ρ x t))
      {w | ∀ k : ℕ, ∃ i : ι, Y.process (s i) w ≤ ((1 / ((k : Time)+1) : Time) : Mass)} = 0 := by sorry
