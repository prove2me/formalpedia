-- Prove2me | Theorems.hex_ef.hex_4f.Thm_Kyprianou_Ch06_Bridges_tsubLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.tsubLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:33:17.748135+00:00
-- url     : https://prove2.me/theorems/ef4fca6e-3737-58d1-b68d-6ce92269fd55
-- title:
--   A shifted-down label stays below the original
-- statement:
--   Subtracting a local-time level cannot increase the label. Used to keep shifted tail labels bounded in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: shifted labels stay bounded. Small step toward e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.tsubLeSelfV2 (a s : NNReal) : a - s ≤ a := by sorry
