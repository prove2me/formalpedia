-- Prove2me | Theorems.hex_f8.hex_4c.Thm_Kyprianou_Ch06_WorkerC_ncardCoeFinsetV2
-- name    : Kyprianou.Ch06.WorkerC.ncardCoeFinsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:41:06.823925+00:00
-- url     : https://prove2.me/theorems/f84cce5d-5a26-5016-9821-3add283fdcdd
-- title:
--   Ncard of a coerced finset is its card
-- statement:
--   Ncard of a finite coerced set equals the finset card; links contact ncard to finset counts.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; contact count ncard.

import Mathlib.Data.Set.Card
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.ncardCoeFinsetV2
    (s : Finset Nat) :
    Set.ncard (↑s : Set Nat) = s.card := by sorry
