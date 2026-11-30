-- Prove2me | Theorems.hex_e0.hex_ea.Thm_LiCriterion_XiGrowth_norm_riemannXi_le_exp
-- name    : LiCriterion.XiGrowth.norm_riemannXi_le_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:18:48.651713+00:00
-- url     : https://prove2.me/theorems/e0ea0333-9681-5092-a7b6-1e73037be841
-- title:
--   Xi Growth: norm riemann Xi le exp
-- statement:
--   **The growth bound for `ξ`.**  For every `z` with `‖z‖ ≥ 1`,
--   `‖ξ z‖ ≤ exp (‖z‖ * (4 log ‖z‖ + K))` for a constant `K` depending only on the kernel data.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L492-L558
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L492-L558

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.norm_riemannXi_le_exp {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖riemannXi z‖
      ≤ rexp (‖z‖ * (4 * Real.log ‖z‖ +
          (max (Real.log (C * (1 + 2/p) + 1)) 0 + 2 + 4 * cst p))) := by sorry
