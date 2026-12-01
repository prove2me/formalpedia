-- Prove2me | Theorems.hex_e8.hex_23.Thm_NotCongruentOne_coprime_xy
-- name    : NotCongruentOne.coprime_xy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:14.429191+00:00
-- url     : https://prove2.me/theorems/e8233e64-e4f3-58d1-95c3-e531fb9601ff
-- title:
--   Not Congruent One: coprime xy
-- statement:
--   In a minimal solution, `x` and `y` are coprime.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L48-L71
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L48-L71

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.coprime_xy {x y z : ℤ} (h : Minimal x y z) : Int.gcd x y = 1 := by sorry
