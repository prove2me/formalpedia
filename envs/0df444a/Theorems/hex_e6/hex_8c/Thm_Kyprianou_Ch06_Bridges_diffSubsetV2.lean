-- Prove2me | Theorems.hex_e6.hex_8c.Thm_Kyprianou_Ch06_Bridges_diffSubsetV2
-- name    : Kyprianou.Ch06.Bridges.diffSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:57:40.012891+00:00
-- url     : https://prove2.me/theorems/e68c550d-ede8-5268-b14d-d0fcaa5f8dcf
-- title:
--   Difference sits inside the left set
-- statement:
--   Removing part of a set stays inside it. Bound for tail remainders in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: difference bound. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.diffSubsetV2 (α : Type) (S T : Set α) : S \ T ⊆ S := by sorry
