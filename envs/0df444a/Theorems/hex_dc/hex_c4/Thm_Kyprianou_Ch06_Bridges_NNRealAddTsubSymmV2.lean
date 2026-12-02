-- Prove2me | Theorems.hex_dc.hex_c4.Thm_Kyprianou_Ch06_Bridges_NNRealAddTsubSymmV2
-- name    : Kyprianou.Ch06.Bridges.NNRealAddTsubSymmV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T15:05:00.589992+00:00
-- url     : https://prove2.me/theorems/dcc43f68-23ea-5c05-82cd-b82c1d979d46
-- title:
--   Symmetric add-tsub cancel for residual shifts
-- statement:
--   For nonnegative labels, adding then subtracting the left summand recovers the right summand; used for residual tail shifts.
-- source:
--   Kyprianou (2006), Chapter 6 excursion label arithmetic; supporting strict-tail regeneration e7998f18.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealAddTsubSymmV2 (a b : NNReal) : (a + b) - a = b := by sorry
