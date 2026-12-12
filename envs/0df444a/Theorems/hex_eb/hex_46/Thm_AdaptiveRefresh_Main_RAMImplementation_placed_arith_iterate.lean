-- Prove2me | Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
-- name    : AdaptiveRefresh.Main.RAMImplementation.placed_arith_iterate
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:48:13.741611+00:00
-- url     : https://prove2.me/theorems/eb463791-ef24-5205-b212-5a600194f75d
-- title:
--   Relocated arithmetic blocks preserve execution
-- statement:
--   Executing a relocated arithmetic block in the enclosing program gives the offset copy of the standalone execution while the block continues running.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.placed_arith_iterate : ∀ (beforeCode code suffix : List VehicleRoutingSurvey.Routing.ArithmeticInstruction) (k : ℕ)
  (a : VehicleRoutingSurvey.Routing.ArithmeticState),
  ((VehicleRoutingSurvey.Routing.arithmeticStep code)^[k] a).halted = Bool.false →
    (VehicleRoutingSurvey.Routing.arithmeticStep
            (AdaptiveRefresh.Main.RAMImplementation.placedArithBlock beforeCode code suffix))^[k]
        (AdaptiveRefresh.Main.RAMImplementation.arithmeticAt beforeCode.length a) =
      AdaptiveRefresh.Main.RAMImplementation.arithmeticAt beforeCode.length
        ((VehicleRoutingSurvey.Routing.arithmeticStep code)^[k] a) := by sorry
