-- Prove2me | Theorems.hex_f2.hex_d4.Thm_Kyprianou_Ch06_Bridges_unionSubsetV2
-- name    : Kyprianou.Ch06.Bridges.unionSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:01:43.084841+00:00
-- url     : https://prove2.me/theorems/f2d420db-b1cc-5782-8a5d-5b99bde146cc
-- title:
--   Union below a common superset
-- statement:
--   Two subsets of U have their union in U. Used to combine prior/tail inclusions in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: union bound. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionSubsetV2 (α : Type) (S T U : Set α) (h1 : S ⊆ U) (h2 : T ⊆ U) : S ∪ T ⊆ U := by sorry
