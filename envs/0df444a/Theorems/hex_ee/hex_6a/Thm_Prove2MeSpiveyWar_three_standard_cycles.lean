-- Prove2me | Theorems.hex_ee.hex_6a.Thm_Prove2MeSpiveyWar_three_standard_cycles
-- name    : Prove2MeSpiveyWar.three_standard_cycles
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:06:31.726485+00:00
-- url     : https://prove2.me/theorems/ee6aefe6-744f-5df4-bf64-bdf5eb731e7d
-- title:
--   Three genuine cycles with their exact first-return times
-- statement:
--   The three listed deals are standard and stay live in all rounds. Their first return times are 90 for decreasing rank, 180 for seat order, and 19320 for clockwise order. [Original source](https://math.colgate.edu/~integers/kg2/kg2.pdf#page=17) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/spivey-multiplayer-war/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/War.lean)
-- source:
--   Michael Z. Spivey, Cycles in War, Question 5, pp. 762–763, https://math.colgate.edu/~integers/kg2/kg2.pdf#page=17

import Definitions.hex_f6.hex_e8.Def_Prove2MeSpiveyWar

open Prove2MeSpiveyWar

open scoped BigOperators

theorem Prove2MeSpiveyWar.three_standard_cycles :
    LiveCycle .rank rankDeal 90 ∧ LiveCycle .seat seatDeal 180 ∧
      LiveCycle .clockwise clockwiseDeal 19320 := by sorry
