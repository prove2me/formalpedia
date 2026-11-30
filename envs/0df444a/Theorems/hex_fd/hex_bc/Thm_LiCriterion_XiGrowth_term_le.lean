-- Prove2me | Theorems.hex_fd.hex_bc.Thm_LiCriterion_XiGrowth_term_le
-- name    : LiCriterion.XiGrowth.term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:14:27.322644+00:00
-- url     : https://prove2.me/theorems/fdbc8389-69f9-5a50-af13-df140ff645a9
-- title:
--   Xi Growth: term le
-- statement:
--   Monotonicity bookkeeping: `a log (a/q)` is dominated by its value at the upper end,
--   after clipping the logarithm at `0`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L335-L349
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L335-L349

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.term_le {a M q : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hq : 0 < q) :
    a * Real.log (a / q) ≤ M * max (Real.log (M / q)) 0 := by sorry
