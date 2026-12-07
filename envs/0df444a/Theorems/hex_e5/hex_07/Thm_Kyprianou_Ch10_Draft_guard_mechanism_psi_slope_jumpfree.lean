-- Prove2me | Theorems.hex_e5.hex_07.Thm_Kyprianou_Ch10_Draft_guard_mechanism_psi_slope_jumpfree
-- name    : Kyprianou.Ch10.Draft.guard_mechanism_psi_slope_jumpfree
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:03.912654+00:00
-- url     : https://prove2.me/theorems/e507958b-d038-51a9-8602-219eb273b8df
-- title:
--   guard mechanism psi slope jumpfree
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
import Mathlib.Data.EReal.Inv
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter

theorem Kyprianou.Ch10.Draft.guard_mechanism_psi_slope_jumpfree :
    ∀ (d : ℝ) (v : ℝ≥0),
      Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v))
        (-d) := by
  sorry
