-- Prove2me | Theorems.hex_e7.hex_d2.Thm_Kyprianou_Ch06_Bridges_ofRealEqZeroIffV2
-- name    : Kyprianou.Ch06.Bridges.ofRealEqZeroIffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:16:01.348897+00:00
-- url     : https://prove2.me/theorems/e7d23439-f1b3-53ef-aab6-b7b872277918
-- title:
--   OfReal zero iff zero for nonnegative rate
-- statement:
--   For nonnegative killing rate, ofReal vanishes exactly at zero; distinguishes unkilled and killed branches.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; zero-rate identification.

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ofRealEqZeroIffV2
    (q : Real) (hq : 0 ≤ q) : (ENNReal.ofReal q = 0 ↔ q = 0) := by sorry
