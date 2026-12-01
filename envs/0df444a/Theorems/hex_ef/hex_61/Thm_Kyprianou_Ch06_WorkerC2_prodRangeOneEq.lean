-- Prove2me | Theorems.hex_ef.hex_61.Thm_Kyprianou_Ch06_WorkerC2_prodRangeOneEq
-- name    : Kyprianou.Ch06.WorkerC2.prodRangeOneEq
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:07:21.474156+00:00
-- url     : https://prove2.me/theorems/ef613ef1-1cfe-5346-832f-ce7a904efb52
-- title:
--   Product over range one
-- statement:
--   M0 base case for f9e8133c mark sums: product/sum over single initial mark equals M0. Supports L_t=Σ_{i=0}^{N_t} M_i at N_t=0.
-- source:
--   Kyprianou Ch.6 irregular M0 base; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.prodRangeOneEq (f : Nat → Real) : ∏ i ∈ Finset.range 1, f i = f 0 := by sorry
