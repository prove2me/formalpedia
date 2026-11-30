-- Prove2me | Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply
-- name    : BN.sub_single_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:10.831719+00:00
-- url     : https://prove2.me/theorems/fb46d7df-e865-5763-9549-8c3ed544341c
-- title:
--   BN: sub single apply
-- statement:
--   The vector `e i - e j` in coordinates.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L104-L107
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L104-L107

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem BN.sub_single_apply [DecidableEq n] {i j : n} (hij : i ≠ j) (a : n) :
    (e i - e j) a = if a = i then (1 : ℝ) else if a = j then -1 else 0 := by sorry
