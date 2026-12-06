-- Prove2me | Theorems.hex_df.hex_63.Thm_Kyprianou_Ch10_Draft_guard_grey_anchor
-- name    : Kyprianou.Ch10.Draft.guard_grey_anchor
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T05:53:15.129963+00:00
-- url     : https://prove2.me/theorems/df6343b2-bb1c-501a-a095-daa4dd6a1371
-- title:
--   guard grey anchor
-- statement:
--   Machine checkable certificate for the Chapter 10 round three audit. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 3 source fidelity and over-constraint audit

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_grey_anchor :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.reciprocalAbsMechanism T 0 = ⊤ ↔ T.killing = 0 := by
  sorry
