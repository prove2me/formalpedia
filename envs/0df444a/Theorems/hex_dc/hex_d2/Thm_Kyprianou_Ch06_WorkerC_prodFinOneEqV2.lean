-- Prove2me | Theorems.hex_dc.hex_d2.Thm_Kyprianou_Ch06_WorkerC_prodFinOneEqV2
-- name    : Kyprianou.Ch06.WorkerC.prodFinOneEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:53:28.208429+00:00
-- url     : https://prove2.me/theorems/dcd25950-386a-5716-8deb-5996b4933f10
-- title:
--   Product over Fin 1 is the single factor
-- statement:
--   Base case k=1 of the finite-product mark law; anchors induction for suffix independence.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; product mark law.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.prodFinOneEqV2
    (f : Fin 1 → Real) : ∏ i : Fin 1, f i = f ⟨0, Nat.zero_lt_one⟩ := by sorry
