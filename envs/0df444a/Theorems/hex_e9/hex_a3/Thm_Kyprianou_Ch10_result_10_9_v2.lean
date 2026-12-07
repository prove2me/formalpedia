-- Prove2me | Theorems.hex_e9.hex_a3.Thm_Kyprianou_Ch10_result_10_9_v2
-- name    : Kyprianou.Ch10.result_10_9_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:39:25.818859+00:00
-- url     : https://prove2.me/theorems/e9a376df-bd5b-5f51-867f-3dd8dec62d11
-- title:
--   Corollary 10.9: total progeny transform on nonnegative time
-- statement:
--   The total progeny on the physical time axis starting at zero has Laplace transform e to the minus x times the branching right inverse. At q=0 the transform means the probability of finite total progeny and uses the largest nonnegative root.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem Kyprianou.Ch10.result_10_9_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      ∀ (x q : Time), 0 < x →
        (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
          Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass)) := by
  sorry
