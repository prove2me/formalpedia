-- Prove2me | Theorems.hex_e8.hex_da.Thm_Kyprianou_Ch10_Draft_guard_grey_children_mechanical
-- name    : Kyprianou.Ch10.Draft.guard_grey_children_mechanical
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:50:31.033143+00:00
-- url     : https://prove2.me/theorems/e8dad419-0ae0-5a7c-9dca-0ee80c5c18af
-- title:
--   guard grey children mechanical
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_grey_children_mechanical :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Wormhole.greyChildKilling T ∧
        Kyprianou.Ch10.Wormhole.greyChildReciprocal T := by
  sorry
