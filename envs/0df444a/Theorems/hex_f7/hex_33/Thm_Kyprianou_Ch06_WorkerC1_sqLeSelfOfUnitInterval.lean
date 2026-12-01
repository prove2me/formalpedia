-- Prove2me | Theorems.hex_f7.hex_33.Thm_Kyprianou_Ch06_WorkerC1_sqLeSelfOfUnitInterval
-- name    : Kyprianou.Ch06.WorkerC1.sqLeSelfOfUnitInterval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:58:59.158737+00:00
-- url     : https://prove2.me/theorems/f733125a-de5f-583e-b50a-3bfe992bab66
-- title:
--   Square bounded by self on unit interval
-- statement:
--   For 93e42cef regular: discount factor q in [0,1] gives q^2<=q, hence r_n<=q_n for second moment E[V^2]<=2.
-- source:
--   Kyprianou Ch.6 regular second-moment step; board M16 r_n<=q_n. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.sqLeSelfOfUnitInterval (a : Real) (h0 : 0 ≤ a) (h1 : a ≤ 1) : a * a ≤ a := by sorry
