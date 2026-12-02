-- Prove2me | Theorems.hex_de.hex_cb.Thm_Kyprianou_Ch06_Bridges_memUnivV2
-- name    : Kyprianou.Ch06.Bridges.memUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:35:23.548314+00:00
-- url     : https://prove2.me/theorems/decbc3d1-b7d0-52d1-84b8-195bd8c654ea
-- title:
--   Every point lies in univ
-- statement:
--   Every label lies in the universal set. Trivial membership base for prior/tail cover arguments in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: univ membership base. Small step toward e7998f18.

import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.memUnivV2 (α : Type) [MeasurableSpace α] (a : α) : a ∈ (Set.univ : Set α) := by sorry
