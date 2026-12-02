-- Prove2me | Theorems.hex_fe.hex_01.Thm_Kyprianou_Ch06_Bridges_residualLifetimeThreeLevelSurvivalIterateV2
-- name    : Kyprianou.Ch06.Bridges.residualLifetimeThreeLevelSurvivalIterateV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:05:36.6954+00:00
-- url     : https://prove2.me/theorems/fe013256-6e93-5e84-8879-513e9b568a3b
-- title:
--   Three-level survival iteration with monotone residuals
-- statement:
--   If s+(t+u) survives then s+t survives and s survives, with the residual after the combined cut monotone below the residual after s. Iterates the two-level step twice via associativity for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small iteration step reusing residualLifetimeTwoLevelSurvivalIterateV2 twice. Strong-Markov factorisation remains in the parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.residualLifetimeThreeLevelSurvivalIterateV2
    (life : WithTop NNReal) (s t u : NNReal) (h : life ≠ ⊤)
    (hstu : ((s + (t + u) : NNReal) : WithTop NNReal) < life) :
    (((s + t : NNReal) : WithTop NNReal) < life) ∧
      ((s : WithTop NNReal) < life) ∧
      (((life.untopD 0 - (s + (t + u)) : NNReal) : WithTop NNReal) ≤
        ((life.untopD 0 - s : NNReal) : WithTop NNReal)) := by sorry
