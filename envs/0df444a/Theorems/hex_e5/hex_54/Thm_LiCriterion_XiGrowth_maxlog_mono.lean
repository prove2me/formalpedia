-- Prove2me | Theorems.hex_e5.hex_54.Thm_LiCriterion_XiGrowth_maxlog_mono
-- name    : LiCriterion.XiGrowth.maxlog_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:16:39.819355+00:00
-- url     : https://prove2.me/theorems/e554fcf1-da1f-4c0f-af1d-5da30ee732de
-- title:
--   Xi Growth: maxlog mono
-- statement:
--   `r ↦ max (log (r/q)) 0` is monotone on `[0, ∞)`, including at `r = 0`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L357-L361
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L357-L361

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.maxlog_mono {q : ℝ} (hq : 0 < q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max (Real.log (a / q)) 0 ≤ max (Real.log (b / q)) 0 := by sorry
