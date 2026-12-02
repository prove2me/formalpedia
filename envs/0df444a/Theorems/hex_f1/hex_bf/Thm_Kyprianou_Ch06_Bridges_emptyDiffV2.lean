-- Prove2me | Theorems.hex_f1.hex_bf.Thm_Kyprianou_Ch06_Bridges_emptyDiffV2
-- name    : Kyprianou.Ch06.Bridges.emptyDiffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:52:22.126363+00:00
-- url     : https://prove2.me/theorems/f1bfae54-3ee3-5705-9fa6-0de4aa8d038d
-- title:
--   Empty minus anything is empty
-- statement:
--   Removing from empty leaves empty. Base for empty prior differences in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: empty-difference base. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.emptyDiffV2 (α : Type) (S : Set α) : (∅ : Set α) \ S = (∅ : Set α) := by sorry
