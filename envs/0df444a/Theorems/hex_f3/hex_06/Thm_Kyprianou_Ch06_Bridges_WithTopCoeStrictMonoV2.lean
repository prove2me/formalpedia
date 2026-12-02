-- Prove2me | Theorems.hex_f3.hex_06.Thm_Kyprianou_Ch06_Bridges_WithTopCoeStrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.WithTopCoeStrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T15:08:28.972689+00:00
-- url     : https://prove2.me/theorems/f3068686-423e-550f-81a3-931969d14b36
-- title:
--   NNReal coe strictly preserves order into WithTop
-- statement:
--   Strict label order embeds into WithTop; used to turn s < a into coe survival inequalities.
-- source:
--   Kyprianou (2006), Chapter 6 excursion label arithmetic; supporting strict-tail regeneration e7998f18.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.WithTopCoeStrictMonoV2 (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by sorry
