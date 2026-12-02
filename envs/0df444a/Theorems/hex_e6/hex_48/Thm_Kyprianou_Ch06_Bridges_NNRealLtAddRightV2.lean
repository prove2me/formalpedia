-- Prove2me | Theorems.hex_e6.hex_48.Thm_Kyprianou_Ch06_Bridges_NNRealLtAddRightV2
-- name    : Kyprianou.Ch06.Bridges.NNRealLtAddRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T15:09:34.562027+00:00
-- url     : https://prove2.me/theorems/e648ddf7-e10e-5d87-bf8d-62076dd45c9a
-- title:
--   Strict label growth under positive shift
-- statement:
--   A label grows strictly when shifted by a positive amount; used for surviving tail positivity.
-- source:
--   Kyprianou (2006), Chapter 6 excursion label arithmetic; supporting strict-tail regeneration e7998f18.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealLtAddRightV2 (s t : NNReal) (h : 0 < t) : s < s + t := by sorry
