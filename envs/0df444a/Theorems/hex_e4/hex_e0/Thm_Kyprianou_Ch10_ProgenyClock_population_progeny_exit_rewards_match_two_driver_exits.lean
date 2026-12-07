-- Prove2me | Theorems.hex_e4.hex_e0.Thm_Kyprianou_Ch10_ProgenyClock_population_progeny_exit_rewards_match_two_driver_exits
-- name    : Kyprianou.Ch10.ProgenyClock.population_progeny_exit_rewards_match_two_driver_exits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:24:06.883339+00:00
-- url     : https://prove2.me/theorems/e4e02e4b-634d-56af-a57b-b0e949263b35
-- title:
--   Both population progeny exit rewards agree with the matched driver rewards
-- statement:
--   Use the exact upper clock and total lifetime. The lower event is finite total progeny without an earlier upper exit; distinct finite strict exit clocks give the lower ordering.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction extendedProgenyLaplace)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.population_progeny_exit_rewards_match_two_driver_exits {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a q : Time)
    (u l : Mass)
    (hClock : (if upcross Y a w = ⊤ then ⊤ else stoppedProgenyV3 Y w (upcross Y a w)) =
      (if u < l then u else ⊤))
    (hLife : l = Progeny.total Y.process w)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0)
    (hOrder : upcross Y a w < ⊤ → upcross Y a w < extinction Y w)
    (hTie : l < ⊤ → l ≠ u) :
    (upcross Y a w < extinction Y w ↔ u < l) ∧
    (upcross Y a w < extinction Y w →
      discountedProgenyV3 Y q w (upcross Y a w) = extendedProgenyLaplace q u) ∧
    (w ∈ LowerProgenyExitV3 Y a ↔ l < u) ∧
    (discountedProgenyV3 Y q w (extinction Y w) = extendedProgenyLaplace q l) := by
  sorry
