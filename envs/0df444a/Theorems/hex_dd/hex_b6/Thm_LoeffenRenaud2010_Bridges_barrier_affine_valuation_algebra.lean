-- Prove2me | Theorems.hex_dd.hex_b6.Thm_LoeffenRenaud2010_Bridges_barrier_affine_valuation_algebra
-- name    : LoeffenRenaud2010.Bridges.barrier_affine_valuation_algebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:51:29.834599+00:00
-- url     : https://prove2.me/theorems/ddb697cc-091b-537b-a8cf-990fd0c63445
-- title:
--   Dividend, survival and deficit formulas assemble the affine barrier value
-- statement:
--   Integrate the base coefficient and collect the three barrier formulas, including the convention of dividing by an infinite right derivative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set intervalIntegral AvramDividend.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_affine_valuation_algebra (W : ℝ → ℝ) (q m S K b x : ℝ)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hW : IntervalIntegrable W volume 0 x)
    (hI : IntervalIntegrable (LoeffenRenaud2010.integratedScale W) volume 0 x) :
    let I := LoeffenRenaud2010.integratedScale W
    let d := scaleDeriv W b
    LoeffenRenaud2010.barrierValue W q m S K b x =
      divE 1 d * W x +
      S * (1 + q*I x - divE (q * W b) d * W x) +
      K * (x - m*I x + q*(∫ y in (0 : ℝ)..x, I y) -
        divE (1 - m*W b + q*I b) d * W x) := by
  sorry
