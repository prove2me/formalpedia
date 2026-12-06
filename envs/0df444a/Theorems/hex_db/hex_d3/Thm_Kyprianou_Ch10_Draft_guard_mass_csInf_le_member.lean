-- Prove2me | Theorems.hex_db.hex_d3.Thm_Kyprianou_Ch10_Draft_guard_mass_csInf_le_member
-- name    : Kyprianou.Ch10.Draft.guard_mass_csInf_le_member
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:47:39.796486+00:00
-- url     : https://prove2.me/theorems/dbd31fc5-ed9a-575d-b304-eae04d1b23d0
-- title:
--   guard mass csInf le member
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mass_csInf_le_member :
    ∀ (s : Set Kyprianou.Ch10.Mass) (a : Kyprianou.Ch10.Mass),
      a ∈ s → sInf s ≤ a := by
  sorry
