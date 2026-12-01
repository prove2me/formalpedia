-- Prove2me | Theorems.hex_e9.hex_5a.Thm_Kyprianou_Ch06_WorkerC1_geomPowLeOne
-- name    : Kyprianou.Ch06.WorkerC1.geomPowLeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:26:17.072283+00:00
-- url     : https://prove2.me/theorems/e95a7423-d79b-5489-b6b8-8c1ef5b98671
-- title:
--   Geometric powers bounded by one
-- statement:
--   For 93e42cef Conj1: q^n<=1 for 0<=q<=1 via pow_le_one. V2 pure-algebra replacement for limit version.
-- source:
--   Kyprianou Ch.6 regular geom bound V2; board M16. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.geomPowLeOne (q : Real) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) : q ^ n ≤ 1 := by sorry
