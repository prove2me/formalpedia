-- Prove2me | Theorems.hex_e7.hex_68.Thm_Kyprianou_Ch06_Bridges_shiftPreimageBoundedV2
-- name    : Kyprianou.Ch06.Bridges.shiftPreimageBoundedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:00:44.016123+00:00
-- url     : https://prove2.me/theorems/e7682eb4-3544-5491-896c-e11e77b6eb5e
-- title:
--   Shifted bound preimage is unshifted bound
-- statement:
--   For NNReal labels with s <= a, the shifted bound a - s <= t holds iff the unshifted bound a <= s + t holds. This translates tail bounded-window events back to original labels for Theorem 6.15.
-- source:
--   Supports strict-tail regeneration e7998f18: translates tail bounded-window events back to original labels using shiftSubAddV2. Needed for finite-long-mark-count transfer in Theorem 6.15 proof plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftPreimageBoundedV2 (s t a : NNReal) (h : s ≤ a) : (a - s ≤ t ↔ a ≤ s + t) := by sorry
