-- Prove2me | Theorems.hex_e3.hex_4c.Thm_Kyprianou_Ch06_Bridges_tailShiftSubRestoreV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftSubRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:27:31.32016+00:00
-- url     : https://prove2.me/theorems/e34ce721-c340-4635-9b13-0abb71f30413
-- title:
--   Tail shift restores the original label
-- statement:
--   Shifting a surviving label down by s and back up restores it. Used to invert the tail map r -> r-s on r>s for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: strict-tail map must be invertible on surviving labels. Small step toward e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailShiftSubRestoreV2 (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s ≤ a.1) : (a.1 - s) + s = a.1 := by sorry
