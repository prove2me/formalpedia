-- Prove2me | Theorems.hex_f3.hex_66.Thm_Kyprianou_Ch10_Draft_guard_mechanism_killing_only_constant
-- name    : Kyprianou.Ch10.Draft.guard_mechanism_killing_only_constant
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:01.291633+00:00
-- url     : https://prove2.me/theorems/f366bf41-3a37-5a35-94f0-478c3390f713
-- title:
--   guard mechanism killing only constant
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mechanism_killing_only_constant :
    ∀ (q : ℝ≥0) (theta : ℝ≥0),
      Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) theta = -(q : ℝ) := by
  sorry
