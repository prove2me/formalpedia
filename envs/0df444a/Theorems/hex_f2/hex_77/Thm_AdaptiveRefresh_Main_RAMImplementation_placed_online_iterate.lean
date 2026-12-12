-- Prove2me | Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
-- name    : AdaptiveRefresh.Main.RAMImplementation.placed_online_iterate
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:48:56.08251+00:00
-- url     : https://prove2.me/theorems/f2778faa-644a-5e8b-a49c-eedc8ea36f73
-- title:
--   Arithmetic blocks embedded in the online RAM
-- statement:
--   An arithmetic block embedded in the online RAM reproduces its relocated arithmetic execution and adds one unit of work per instruction.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.placed_online_iterate : ∀ (beforeCode suffix : AdaptiveRefresh.Main.OnlineProgram)
  (code : List VehicleRoutingSurvey.Routing.ArithmeticInstruction) (n m b T k : ℕ) (η : ℝ)
  (G : AdaptiveRefresh.Main.Graph) (dec : Bool) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ)
  (s : AdaptiveRefresh.Main.InteractionState) (a : VehicleRoutingSurvey.Routing.ArithmeticState),
  s.done = Bool.false →
    ((VehicleRoutingSurvey.Routing.arithmeticStep code)^[k] a).halted = Bool.false →
      (AdaptiveRefresh.Main.onlineStep (AdaptiveRefresh.Main.RAMImplementation.placedOnlineBlock beforeCode code suffix)
              n m b T η G dec S ω)^[k]
          { machine := AdaptiveRefresh.Main.RAMImplementation.arithmeticAt (List.length beforeCode) a, G := s.G,
            message := s.message, history := s.history, outputs := s.outputs, work := s.work, done := s.done } =
        {
          machine :=
            AdaptiveRefresh.Main.RAMImplementation.arithmeticAt (List.length beforeCode)
              ((VehicleRoutingSurvey.Routing.arithmeticStep code)^[k] a),
          G := s.G, message := s.message, history := s.history, outputs := s.outputs, work := s.work + k,
          done := s.done } := by sorry
