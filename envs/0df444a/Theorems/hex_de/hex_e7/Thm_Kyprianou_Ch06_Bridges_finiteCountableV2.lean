-- Prove2me | Theorems.hex_de.hex_e7.Thm_Kyprianou_Ch06_Bridges_finiteCountableV2
-- name    : Kyprianou.Ch06.Bridges.finiteCountableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:45:24.286359+00:00
-- url     : https://prove2.me/theorems/dee7e0e9-2bac-5690-ace1-1663bd5217c9
-- title:
--   Finite sets are countable
-- statement:
--   If s is finite then s is countable. Lifts finite windows to countable configurations in Theorem 6.15.
-- source:
--   Supports countability for bb6645a7 preterminal configurations. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteCountableV2 {α : Type} (s : Set α) (h : s.Finite) : s.Countable := by sorry
