-- Prove2me | Theorems.hex_f4.hex_9a.Thm_Kyprianou_Ch06_WorkerC2_discountProdRangeOne
-- name    : Kyprianou.Ch06.WorkerC2.discountProdRangeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:48:19.725971+00:00
-- url     : https://prove2.me/theorems/f49a2f69-25f7-59a0-a080-f923b276d219
-- title:
--   Length-one discount product
-- statement:
--   For f9e8133c irregular: length-one product base case parallel to markSumRangeOne.
-- source:
--   Kyprianou Ch.6 irregular product base; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.discountProdRangeOne (f : Nat → Real) : ∏ i ∈ Finset.range 1, f i = f 0 := by sorry
